module

public import QatlibQuantumCircuits.Papers.DepthOpt12.BoundedSearch
public import Qatlib.Concepts.Circuit.Gates.GateVocabulary.GateVocab.GateVocabulary

/-!
# Budget boundaries for the printed MITM-factor algorithm

Amy et al., arXiv:1206.0758v3, §3, p. 6. At cap one the printed
loop also tests depth two. The allowed single-wire layers are the identity,
S and its inverse. The target S² is Pauli Z. No parallelization of
two nontrivial gates on that one wire is available.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DepthOpt12

open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Foundations.PureStateMath

variable {G : Type*} [Group G]

/-- Existence of a hit among the printed odd and even collision tests. -/
def printedHit (layers : Set G) (U : G) (cap : ℕ) : Prop :=
  ∃ i : ℕ, 1 ≤ i ∧ i ≤ (cap + 1) / 2 ∧
    ∃ V W : G, (V ∈ depthSet layers (i - 1) ∨ V ∈ depthSet layers i) ∧
      W ∈ depthSet layers i ∧ V⁻¹ * U = W

/-- Zero iterations omit even the empty circuit for the identity. -/
theorem zero_cap (layers : Set G) : ¬ printedHit layers 1 0 ∧ (1 : G) ∈ depthSet layers 0 := by
  refine ⟨?_, [], rfl, by simp, rfl⟩
  rintro ⟨i, hi, h, _⟩
  omega

/-- An order-four generator and its inverse exhibit the extra even-depth hit. -/
theorem odd_cap_hit (s : G) (hne : s * s ≠ 1) (hfour : (s * s) * (s * s) = 1) :
    let L := allowed [1, s, s⁻¹]
    (∀ g ∈ L, g⁻¹ ∈ L) ∧ printedHit L (s * s) 1 ∧
      (∀ d ≤ 1, s * s ∉ depthSet L d) ∧ s * s ∈ depthSet L 2 := by
  have hs : s ≠ 1 := by intro h; exact hne (by rw [h, one_mul])
  have h1 : s * s ≠ s := by
    intro h
    exact hs (mul_left_cancel (h.trans (mul_one s).symm))
  have h2 : s * s ≠ s⁻¹ := by
    intro h
    apply hs
    calc
      s = (s * s) * (s * s) := by rw [mul_assoc, h, mul_inv_cancel, mul_one]
      _ = 1 := hfour
  have once : s ∈ depthSet (allowed [1, s, s⁻¹]) 1 :=
    ⟨[s], rfl, by simp [allowed], by simp⟩
  refine ⟨?_, ⟨1, le_rfl, by decide, s, s, Or.inr once, once, inv_mul_cancel_left _ _⟩,
    ?_, [s, s], rfl, by simp [allowed], by simp⟩
  · intro g hg
    simp only [allowed, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> simp [allowed]
  · rintro d hd ⟨w, hw, mem, eq⟩
    cases w with
    | nil => exact hne eq.symm
    | cons a w =>
      cases w with
      | nil =>
        have ha := mem a (by simp)
        have e : a = s * s := by simpa using eq
        rw [e] at ha
        simp [allowed, hne, h1, h2] at ha
      | cons b w => simp at hw; omega

/-- Qatlib's Boolean phase gate considered as a unitary layer. -/
noncomputable def sLayer : Matrix.unitaryGroup Bool ℂ := ⟨phaseS, phaseS_unitary⟩

/-- The extra hit is Pauli Z, which is infeasible at depth one. -/
theorem phase_budget :
    let layers := [1, sLayer, sLayer⁻¹]
    let target := sLayer * sLayer
    target.val = PauliZ ∧ (∀ g ∈ allowed layers, g⁻¹ ∈ allowed layers) ∧
      printedHit (allowed layers) target 1 ∧
      (∀ d ≤ 1, target ∉ depthSet (allowed layers) d) ∧ target ∈ depthSet (allowed layers) 2 := by
  refine ⟨phaseS_square, odd_cap_hit sLayer ?_ ?_⟩
  · intro h
    have bad : phaseS * phaseS = (1 : Matrix Bool Bool ℂ) := congrArg Subtype.val h
    rw [phaseS_square] at bad
    have := congrFun (congrFun bad true) true
    norm_num [PauliZ] at this
  · apply Subtype.ext
    change phaseS * phaseS * (phaseS * phaseS) = 1
    rw [phaseS_square, pauliZ_mul_self]

end QatlibQuantumCircuits.DepthOpt12
