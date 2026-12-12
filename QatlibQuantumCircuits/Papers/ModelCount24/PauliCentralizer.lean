module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.NormNum

/-! # Determining a scalar from single-wire Pauli actions

Mei et al., arXiv:2403.18813v1, Theorem 1. On the Boolean
computational basis, a Z action changes a sign and an X action flips
one coordinate. Their common commutant consists of scalar operators.
-/

@[expose] public section

namespace QatlibQuantumCircuits.ModelCount24

open Matrix

/-- Flip the chosen Boolean coordinate. -/
def flip {Wire : Type*} [DecidableEq Wire]
    (wire : Wire) (label : Wire → Bool) : Wire → Bool :=
  Function.update label wire (!label wire)

/-- The diagonal entry of Z at a single Boolean label. -/
def sign (bit : Bool) : ℂ := if bit then -1 else 1

private theorem diagonal_constant {Wire : Type*} [DecidableEq Wire] [Fintype Wire]
    (f : (Wire → Bool) → ℂ) (flipEq : ∀ wire label, f (flip wire label) = f label)
    (first last : Wire → Bool) : f first = f last := by
  let middle (s : Finset Wire) : Wire → Bool := fun i => if i ∈ s then last i else first i
  have invariant (s : Finset Wire) : f (middle s) = f first := by
    induction s using Finset.induction_on with
    | empty => simp [middle]
    | insert i s absent ih =>
        by_cases same : first i = last i
        · have sameLabel : middle (insert i s) = middle s := by
            funext j
            by_cases ji : j = i
            · subst j
              simp [middle, absent, same]
            · simp [middle, ji]
          rw [sameLabel, ih]
        · have toggled : middle (insert i s) = flip i (middle s) := by
            funext j
            by_cases ji : j = i
            · subst j
              have opposite : last i = !first i := by
                cases h₁ : first i <;> cases h₂ : last i <;> simp_all
              simp [middle, flip, absent, opposite]
            · simp [middle, flip, ji]
          rw [toggled, flipEq, ih]
  symm
  simpa [middle] using invariant Finset.univ

/-- If an operator commutes with each Z sign action and its entries are
unchanged by simultaneous X flips of row and column, it is scalar.
The hypotheses are expressed entrywise on Boolean basis labels. -/
theorem scalar_of_pauli_actions {Wire : Type*} [DecidableEq Wire] [Fintype Wire]
    (operator : Matrix (Wire → Bool) (Wire → Bool) ℂ)
    (signEq : ∀ wire a b, sign (a wire) * operator a b = operator a b * sign (b wire))
    (flipEq : ∀ wire a b, operator (flip wire a) (flip wire b) = operator a b) :
    ∃ coefficient : ℂ, operator = coefficient • (1 : Matrix (Wire → Bool) (Wire → Bool) ℂ) := by
  classical
  let zeroLabel : Wire → Bool := fun _ => false
  refine ⟨operator zeroLabel zeroLabel, ?_⟩
  ext a b
  by_cases identical : a = b
  · subst b
    have same := diagonal_constant (fun label => operator label label)
      (fun wire label => flipEq wire label label) a zeroLabel
    simpa using same
  · have different : ∃ wire, a wire ≠ b wire := by
      by_contra h
      push Not at h
      exact identical (funext h)
    obtain ⟨wire, different⟩ := different
    have zero : operator a b = 0 := by
      by_contra nonzero
      have eq := signEq wire a b
      rw [mul_comm (sign (a wire))] at eq
      have same := mul_left_cancel₀ nonzero eq
      cases ha : a wire <;> cases hb : b wire
      · exact different (ha.trans hb.symm)
      · norm_num [sign, ha, hb] at same
      · norm_num [sign, ha, hb] at same
      · exact different (ha.trans hb.symm)
    simp [identical, zero]

/-- The matrix of X on one wire, extended by identity on the other wires. -/
def xGate {Wire : Type*} [DecidableEq Wire] [Fintype Wire] (wire : Wire) :
    Matrix (Wire → Bool) (Wire → Bool) ℂ :=
  fun a b => if a = flip wire b then 1 else 0

/-- The matrix of Z on one wire, extended by identity on the other wires. -/
def zGate {Wire : Type*} [DecidableEq Wire] [Fintype Wire] (wire : Wire) :
    Matrix (Wire → Bool) (Wire → Bool) ℂ :=
  Matrix.diagonal fun label => sign (label wire)

private theorem flip_twice {Wire : Type*} [DecidableEq Wire] (wire : Wire)
    (label : Wire → Bool) :
    flip wire (flip wire label) = label := by
  funext i
  by_cases same : i = wire
  · subst i
    simp [flip]
  · simp [flip, same]

/-- An operator commuting with the X and Z matrices on each wire is a
scalar matrix. -/
theorem scalar_of_pauli_commute {Wire : Type*} [DecidableEq Wire] [Fintype Wire]
    (operator : Matrix (Wire → Bool) (Wire → Bool) ℂ)
    (xCommute : ∀ i, xGate i * operator = operator * xGate i)
    (zCommute : ∀ i, zGate i * operator = operator * zGate i) :
    ∃ coefficient : ℂ, operator = coefficient • (1 : Matrix (Wire → Bool) (Wire → Bool) ℂ) := by
  apply scalar_of_pauli_actions operator
  · intro i a b
    have h := congrArg (fun matrix : Matrix (Wire → Bool) (Wire → Bool) ℂ => matrix a b) (zCommute i)
    simpa only [zGate, Matrix.diagonal_mul, Matrix.mul_diagonal] using h
  · intro i a b
    have h := congrArg (fun matrix : Matrix (Wire → Bool) (Wire → Bool) ℂ => matrix (flip i a) b)
      (xCommute i)
    have leftEval : (xGate i * operator) (flip i a) b = operator a b := by
      rw [Matrix.mul_apply, Fintype.sum_eq_single a]
      · simp [xGate]
      · intro j notEqual
        have different : flip i a ≠ flip i j := fun h =>
          notEqual (by simpa only [flip_twice] using congrArg (flip i) h.symm)
        simp [xGate, different]
    have rightEval : (operator * xGate i) (flip i a) b = operator (flip i a) (flip i b) := by
      rw [Matrix.mul_apply, Fintype.sum_eq_single (flip i b)]
      · simp [xGate]
      · intro j different
        simp [xGate, different]
    exact (leftEval.symm.trans (h.trans rightEval)).symm

/-- Equality of the conjugated X and Z generators forces equality
of the two unitary matrices up to a single unit-modulus scalar. -/
theorem phase_equiv_of_pauli_conjugates {Wire : Type*} [DecidableEq Wire] [Fintype Wire]
    (actual reference : Matrix (Wire → Bool) (Wire → Bool) ℂ)
    (actualUnitary : actualᴴ * actual = 1)
    (referenceLeft : referenceᴴ * reference = 1)
    (referenceRight : reference * referenceᴴ = 1)
    (xSame : ∀ i, actual * xGate i * actualᴴ = reference * xGate i * referenceᴴ)
    (zSame : ∀ i, actual * zGate i * actualᴴ = reference * zGate i * referenceᴴ) :
    ∃ phase : ℂ, Complex.normSq phase = 1 ∧ actual = phase • reference := by
  have commutes (gate : Matrix (Wire → Bool) (Wire → Bool) ℂ)
      (same : actual * gate * actualᴴ = reference * gate * referenceᴴ) :
      gate * (referenceᴴ * actual) = (referenceᴴ * actual) * gate := by
    calc
      gate * (referenceᴴ * actual) =
          referenceᴴ * (reference * gate * referenceᴴ) * actual := by
            simp only [← Matrix.mul_assoc, referenceLeft, Matrix.one_mul]
      _ = referenceᴴ * (actual * gate * actualᴴ) * actual := by rw [same]
      _ = (referenceᴴ * actual) * gate := by
            simp only [Matrix.mul_assoc, actualUnitary, Matrix.mul_one]
  obtain ⟨phase, scalar⟩ := scalar_of_pauli_commute (referenceᴴ * actual)
    (fun i => commutes _ (xSame i)) (fun i => commutes _ (zSame i))
  have eq : actual = phase • reference := by
    calc
      actual = reference * (referenceᴴ * actual) := by
        rw [← Matrix.mul_assoc, referenceRight, Matrix.one_mul]
      _ = phase • reference := by
        rw [scalar, Matrix.mul_smul, Matrix.mul_one]
  refine ⟨phase, ?_, eq⟩
  have unitary := actualUnitary
  rw [eq, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, referenceLeft]
    at unitary
  let label : Wire → Bool := fun _ => false
  have scalarUnit := congrArg (fun matrix : Matrix (Wire → Bool) (Wire → Bool) ℂ =>
    matrix label label) unitary
  have normCast : (Complex.normSq phase : ℂ) = 1 := by
    rw [Complex.normSq_eq_conj_mul_self]
    simpa using scalarUnit
  exact_mod_cast normCast

/-- The single-wire X and Z conjugation tests characterize unitary
equivalence up to global phase. -/
theorem phase_equiv_iff_pauli_conjugates {Wire : Type*} [DecidableEq Wire] [Fintype Wire]
    (actual reference : Matrix (Wire → Bool) (Wire → Bool) ℂ)
    (actualUnitary : actualᴴ * actual = 1)
    (referenceLeft : referenceᴴ * reference = 1)
    (referenceRight : reference * referenceᴴ = 1) :
    (∃ phase : ℂ, Complex.normSq phase = 1 ∧ actual = phase • reference) ↔
      (∀ i, actual * xGate i * actualᴴ = reference * xGate i * referenceᴴ) ∧
      (∀ i, actual * zGate i * actualᴴ = reference * zGate i * referenceᴴ) := by
  constructor
  · rintro ⟨phase, unit, eq⟩
    have unitCast : (Complex.normSq phase : ℂ) = 1 := by exact_mod_cast unit
    rw [Complex.normSq_eq_conj_mul_self, mul_comm] at unitCast
    change phase * star phase = 1 at unitCast
    have same (gate : Matrix (Wire → Bool) (Wire → Bool) ℂ) :
        actual * gate * actualᴴ = reference * gate * referenceᴴ := by
      rw [eq, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, unitCast, one_smul]
    exact ⟨fun i => same (xGate i), fun i => same (zGate i)⟩
  · rintro ⟨xSame, zSame⟩
    exact phase_equiv_of_pauli_conjugates actual reference actualUnitary referenceLeft
      referenceRight xSame zSame

end QatlibQuantumCircuits.ModelCount24
