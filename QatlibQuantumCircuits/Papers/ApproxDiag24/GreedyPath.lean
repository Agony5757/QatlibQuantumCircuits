module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.PathChoice
public import Mathlib.Data.Fintype.Card

/-!
# A bounded greedy walk and its exact stopping condition
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ApproxDiag24.Path

variable {α : Type*} {R : α → α → Prop}

def run (step : List α → Option (List α)) : ℕ → List α → List α
  | 0,p => p
  | n+1,p =>
    match step p with
    | none => p
    | some q => run step n q

def Progress (R : α → α → Prop) (ok : List α → Prop)
    (step : List α → Option (List α)) :=
  ∀ p q, Valid R p → ok p → step p = some q →
    Valid R q ∧ ok q ∧ ∃ x, Grows p q x

structure Outcome (R : α → α → Prop) (ok : List α → Prop)
    (step : List α → Option (List α)) (n : ℕ) (p q : List α) : Prop where
  valid : Valid R q
  allowed : ok q
  start : q.head? = p.head?
  keeps : p ⊆ q
  upper : q.length ≤ p.length + n
  stopped : q.length = p.length + n ∨ step q = none

theorem run_outcome {ok : List α → Prop} {step : List α → Option (List α)}
    (h : Progress R ok step) (n : ℕ) {p : List α} (hp : Valid R p) (ho : ok p) :
    Outcome R ok step n p (run step n p) := by
  induction n generalizing p with
  | zero => exact ⟨hp,ho,rfl,List.Subset.refl _,le_rfl,Or.inl rfl⟩
  | succ n ih =>
    rw [run]
    cases he : step p with
    | none => exact ⟨hp,ho,rfl,List.Subset.refl _,Nat.le_add_right ..,Or.inr he⟩
    | some q =>
      obtain ⟨hv,hq,x,hg⟩ := h p q hp ho he
      have ht := ih hv hq
      have hl : q.length + n = p.length + (n+1) := by rw [hg.length]; omega
      exact ⟨ht.valid,ht.allowed,ht.start.trans hg.start,(fun {_} hm => ht.keeps (hg.keeps hm)),
        ht.upper.trans_eq hl,ht.stopped.imp_left (fun e => e.trans hl)⟩

variable [Fintype α]

theorem selection (w : α → ℝ) (ε : ℝ) {C : ℕ} {p : List α} (hp : Valid R p)
    (hc : p.length ≤ C+2) :
    let q := run (direct R w ε) (C+2-p.length) p
    Valid R q ∧ q.head? = p.head? ∧ p ⊆ q ∧ q.length ≤ C+2 ∧
      (q.length = C+2 ∨ ¬ ∃ x, Available R w ε q x) := by
  have h : Progress R (fun _ => True) (direct R w ε) := by
    intro u v hu _ he
    obtain ⟨x,_,hv,hg⟩ := direct_best hu he
    exact ⟨hv,trivial,x,hg⟩
  have hr := run_outcome h (C+2-p.length) hp trivial
  have ha : p.length + (C+2-p.length) = C+2 := by omega
  exact ⟨hr.valid,hr.start,hr.keeps,hr.upper.trans_eq ha,
    hr.stopped.imp (fun he => he.trans ha) (direct_none ..).mp⟩

theorem vertex_cap {p : List α} (h : Valid R p) : p.length ≤ Fintype.card α :=
  h.1.length_le_card

end QatlibQuantumCircuits.ApproxDiag24.Path
