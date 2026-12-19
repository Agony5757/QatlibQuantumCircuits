module

public import QatlibQuantumCircuits.Papers.ExactCT14.PairWord

/-!
# Realizing an arbitrary two-level gate

Choose a bit on which the two labels differ. If both bits differ, a single
CNOT makes the other bit equal. Conjugating by this involution realizes the
original ordered pair. All bounds are for the same concrete circuits.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ExactCT14.CT

open Qatlib.Foundations.PureStateMath

variable {n : ℕ} {t : Fin n} {i j : Reg n}

private theorem updated {x : Reg n} (h : ∀ l, l ≠ t → x l = i l) :
    Function.update x t (i t) = i := by
  funext l
  by_cases e : l = t
  · subst l; simp
  · simpa [e] using h l e

private theorem within_fibre (k : Kind) (ht : i t ≠ j t)
    (hi : ∀ l, l ≠ t → i l = j l) (ψ : QState (Reg n)) (x : Reg n)
    (hx : ∀ l, l ≠ t → x l = i l) :
    k.localPair (i t) (fun b => ψ (Function.update x t b)) (x t) = k.pair i j ψ x := by
  have hn : (!i t) = j t := (show ∀ a b : Bool, a ≠ b → (!a) = b by decide) _ _ ht
  have hj (l : Fin n) (hl : l ≠ t) := (hx l hl).trans (hi l hl)
  simp only [Kind.localPair,hn,updated hx,updated hj]
  by_cases e : x t = i t
  · have ex : x=i := by simpa only [← e,Function.update_eq_self] using updated hx
    subst x; simp [Kind.pair]
  · have et : x t = j t := by
      rw [← hn]
      exact (show ∀ a b : Bool, a ≠ b → a = (!b) by decide) _ _ e
    have ex : x=j := by simpa only [← et,Function.update_eq_self] using updated hj
    have ne : x ≠ i := fun he => e (congrFun he t)
    simp only [Kind.pair,ite_eq_right e,ite_eq_right ne,ite_eq_left ex]

/-- A pair differing only at the target is selected by at most one further test. -/
theorem aligned_pair (hn : n ≤ 2) (k : Kind) (ht : i t ≠ j t)
    (hi : ∀ l, l ≠ t → i l = j l) : Realizes (k.pair i j) 26 := by
  obtain ⟨s,hs⟩ := other_test hn t i
  apply ((target_realizes t (k.word (i t) s)).mono (k.word_length _ _)).eq
  intro ψ x
  rw [atTarget,Kind.word_correct]
  split
  next he => exact within_fibre k ht hi ψ x ((hs x).mp he)
  next he =>
    have hxi : x ≠ i := fun e => he ((hs x).mpr (fun l _ => congrFun e l))
    have hxj : x ≠ j := fun e =>
      he ((hs x).mpr (fun l hl => (congrFun e l).trans (hi l hl).symm))
    simp [Kind.pair,hxi,hxj]

/-- Basis permutation for a data CNOT. -/
def shear (c t : Fin n) (x : Reg n) : Reg n := Function.update x t (x t ^^ x c)

theorem shear_involutive {c : Fin n} (h : c ≠ t) : Function.Involutive (shear c t) := by
  intro x
  simp [shear,h]

theorem shear_realizes {c : Fin n} (h : c ≠ t) :
    Realizes (fun ψ x => ψ (shear c t x)) 1 := by
  apply (target_realizes t [.cx ⟨c,h⟩]).eq
  intro ψ x
  rw [atTarget,Prim.run_cx,Prim.run_nil]
  rfl

private theorem pair_conjugate (k : Kind) (σ : Reg n → Reg n) (h : Function.Involutive σ)
    (i j : Reg n) (ψ : QState (Reg n)) (x : Reg n) :
    k.pair (σ i) (σ j) (fun y => ψ (σ y)) (σ x) = k.pair i j ψ x := by
  simp only [Kind.pair,h i,h j,h x,h.injective.eq_iff]

/-- A forward and backward CNOT suffice to reduce an arbitrary pair to one
control and one target, even for a reversed Hadamard. -/
theorem pair_realizes (hn : n ≤ 2) (k : Kind) (hne : i ≠ j) : Realizes (k.pair i j) 28 := by
  obtain ⟨t,ht⟩ : ∃ t, i t ≠ j t := by
    by_contra! h
    exact hne (funext h)
  by_cases hi : ∀ l, l ≠ t → i l = j l
  · exact (aligned_pair hn k ht hi).mono (by decide)
  push Not at hi
  obtain ⟨c,hc,hc'⟩ := hi
  have e : shear t c i t ≠ shear t c j t := by simpa [shear,Ne.symm hc] using ht
  have f (l : Fin n) (hl : l ≠ t) : shear t c i l = shear t c j l := by
    have h : l=c := congrArg Subtype.val (other_unique hn t ⟨l,hl⟩ ⟨c,hc⟩)
    subst l
    simp only [shear,Function.update_self]
    exact (show ∀ a b u v : Bool, a ≠ b → u ≠ v → (a ^^ u) = (b ^^ v) by decide) _ _ _ _ hc' ht
  have r := shear_realizes (Ne.symm hc)
  apply (r.comp ((aligned_pair hn k e f).comp r)).eq
  exact pair_conjugate k _ (shear_involutive (Ne.symm hc)) i j

/-- All three elementary gates compile with at most 65 physical letters. -/
theorem letter_realizes (hn : n ≤ 2) (g : Elem (Reg n)) : Realizes g.act 65 := by
  cases g with
  | phase i => exact phase_realizes hn i
  | swap i j h => exact (pair_realizes hn .exchange h).mono (by decide)
  | had i j h => exact (pair_realizes hn .hadamard h).mono (by decide)

end QatlibQuantumCircuits.ExactCT14.CT
