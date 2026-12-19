module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.Paths
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max

/-!
# Finite maximization over admissible next vertices

The choice is made after scanning the entire candidate set. The empty
case is explicit and a tie may be resolved by any maximizer.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ApproxDiag24.Path

variable {α : Type*} [Fintype α]

def Best (score : α → ℝ) (P : α → Prop) (x : α) : Prop :=
  P x ∧ ∀ y, P y → score y ≤ score x

theorem best_exists (score : α → ℝ) (P : α → Prop) (h : ∃ x, P x) :
    ∃ x, Best score P x := by
  classical
  have hn : (Finset.univ.filter P).Nonempty := by simpa [Finset.Nonempty] using h
  obtain ⟨x,hx,hm⟩ := Finset.exists_max_image _ score hn
  exact ⟨x,(Finset.mem_filter.mp hx).2,fun y hy => hm y (by simp [hy])⟩

open scoped Classical in
def pick (score : α → ℝ) (P : α → Prop) : Option α :=
  if h : ∃ x, P x then some (best_exists score P h).choose else none

theorem pick_none (score : α → ℝ) (P : α → Prop) :
    pick score P = none ↔ ¬∃ x, P x := by simp [pick]

theorem pick_best {score : α → ℝ} {P : α → Prop} {x : α} (h : pick score P = some x) :
    Best score P x := by
  unfold pick at h
  split at h
  · rename_i hx
    obtain rfl := Option.some.inj h
    exact (best_exists score P hx).choose_spec
  · contradiction

def Active (w : α → ℝ) (ε : ℝ) (p : List α) (x : α) :=
  x ∉ p ∧ 1/2 - ε < w x

def Adjacent (R : α → α → Prop) (p : List α) (x : α) :=
  ∃ z, p.getLast? = some z ∧ R z x

def Available (R : α → α → Prop) (w : α → ℝ) (ε : ℝ) (p : List α) (x : α) :=
  Active w ε p x ∧ Adjacent R p x

omit [Fintype α] in
theorem relax {w : α → ℝ} {ε δ : ℝ} {p : List α} {x : α}
    (h : Active w ε p x) (he : ε ≤ δ) : Active w δ p x :=
  ⟨h.1,(sub_le_sub_left he _).trans_lt h.2⟩

def direct (R : α → α → Prop) (w : α → ℝ) (ε : ℝ) (p : List α) :=
  (pick w (Available R w ε p)).map fun x => p ++ [x]

theorem direct_none (R : α → α → Prop) (w : α → ℝ) (ε : ℝ) (p : List α) :
    direct R w ε p = none ↔ ¬∃ x, Available R w ε p x := by
  rw [direct,Option.map_eq_none_iff,pick_none]

theorem direct_best {R : α → α → Prop} {w : α → ℝ} {ε : ℝ} {p q : List α}
    (h : Valid R p) (he : direct R w ε p = some q) :
    ∃ x, Best w (Available R w ε p) x ∧ Valid R q ∧ Grows p q x := by
  obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp he
  have hb := pick_best hx
  obtain ⟨z,hz,ha⟩ := hb.1.2
  exact ⟨x,hb,snoc h hz ha hb.1.1.1⟩

end QatlibQuantumCircuits.ApproxDiag24.Path
