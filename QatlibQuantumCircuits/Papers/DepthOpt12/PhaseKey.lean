module

public import QatlibQuantumCircuits.Papers.ExactCT14.Denominators
import Mathlib.Tactic.LinearCombination

/-!
# A symbolic key modulo global phase

The reference is the first nonzero entry in the fixed scan. Multiplication
by its conjugate distinguishes the phase orbits and stays in the dyadic
cyclotomic ring. The resulting key is a comparison object and need not
itself be unitary.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.DepthOpt12

open Matrix ExactCT14
open scoped ComplexConjugate Classical

variable {I : Type*}

/-- First nonzero element in a fixed entry order, with zero as the default. -/
def reference (A : Matrix I I ℂ) : List (I × I) → ℂ
  | [] => 0
  | p::ps => if A p.1 p.2 = 0 then reference A ps else A p.1 p.2

theorem reference_zero (A : Matrix I I ℂ) (ps : List (I × I)) :
    reference A ps = 0 ↔ ∀ p ∈ ps, A p.1 p.2 = 0 := by
  induction ps with
  | nil => simp [reference]
  | cons p ps ih =>
    by_cases h : A p.1 p.2 = 0 <;> simp [reference,h,ih]

theorem reference_scale (z : ℂ) (A : Matrix I I ℂ) (ps : List (I × I)) :
    reference (z • A) ps = z * reference A ps := by
  by_cases hz : z=0
  · subst z; simp [reference_zero]
  induction ps with
  | nil => simp [reference]
  | cons p ps ih =>
    by_cases h : A p.1 p.2 = 0 <;> simp [reference,h,ih,hz]

/-- The key used to remove the first nonzero entry's phase without a square root. -/
def phaseKey (ps : List (I × I)) (A : Matrix I I ℂ) := conj (reference A ps) • A

def PhaseEquivalent (A B : Matrix I I ℂ) : Prop :=
  ∃ z : ℂ, conj z * z = 1 ∧ B = z • A

theorem key_invariant {A B : Matrix I I ℂ} (ps : List (I × I)) (h : PhaseEquivalent A B) :
    phaseKey ps A = phaseKey ps B := by
  obtain ⟨z,hz,rfl⟩ := h
  unfold phaseKey
  rw [reference_scale,map_mul,smul_smul,mul_right_comm _ _ z,hz,one_mul]

/-- Equality of the scaled keys is also sufficient for phase equivalence. -/
theorem key_complete {A B : Matrix I I ℂ} {ps : List (I × I)}
    (hn : reference B ps ≠ 0) (e : phaseKey ps A = phaseKey ps B) : PhaseEquivalent A B := by
  have he := congrArg (fun M => reference M ps) e
  simp only [phaseKey,reference_scale] at he
  let a := reference A ps
  let b := reference B ps
  have h : conj b ≠ 0 := (map_ne_zero _).mpr hn
  refine ⟨conj a / conj b,?_,?_⟩
  · rw [map_div₀,starRingEnd_self_apply,starRingEnd_self_apply,div_mul_div_comm,
      mul_comm a,mul_comm b]
    exact (div_eq_one_iff_eq (mul_ne_zero h hn)).mpr he
  · unfold phaseKey at e
    have g := congrArg (fun M => (conj b)⁻¹ • M) e
    change (conj b)⁻¹ • (conj a • A) = (conj b)⁻¹ • (conj b • B) at g
    rw [inv_smul_smul₀ h,smul_smul,← div_eq_inv_mul] at g
    exact g.symm

theorem key_iff [Fintype I] [DecidableEq I] [Nonempty I]
    (A B : unitaryGroup I ℂ) (ps : List (I × I)) (all : ∀ p, p ∈ ps) :
    phaseKey ps A.val = phaseKey ps B.val ↔ PhaseEquivalent A.val B.val := by
  have hn : reference B.val ps ≠ 0 := by
    intro h
    have hz : B.val = 0 := Matrix.ext fun i j => (reference_zero _ _).mp h (i,j) (all _)
    have e := mem_unitaryGroup_iff.mp B.property
    rw [hz,zero_mul] at e
    exact zero_ne_one e
  exact ⟨key_complete hn,key_invariant ps⟩

private theorem ref_dyadic (A : Matrix I I ℂ) (h : ∀ i j, Dyadic (A i j)) (ps : List (I × I)) :
    Dyadic (reference A ps) := by
  induction ps with
  | nil => exact ⟨0,by simp [reference]⟩
  | cons p ps ih =>
    rw [reference]
    split
    · exact ih
    · exact h _ _

/-- The key can be formed symbolically in the same dyadic ring. -/
theorem dyadic_key (A : Matrix I I ℂ) (h : ∀ i j, Dyadic (A i j))
    (ps : List (I × I)) (i j : I) : Dyadic (phaseKey ps A i j) := by
  obtain ⟨k,hk⟩ := ref_dyadic A h ps
  obtain ⟨l,hl⟩ := h i j
  have g := cyclo.mul_mem (conj_mem hk) hl
  rw [map_mul,map_pow,map_ofNat] at g
  refine ⟨k+l,?_⟩
  rw [phaseKey,Matrix.smul_apply,smul_eq_mul,pow_add,mul_mul_mul_comm]
  exact g

end QatlibQuantumCircuits.DepthOpt12
