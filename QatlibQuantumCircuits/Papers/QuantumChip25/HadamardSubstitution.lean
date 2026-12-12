module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Ring

/-! # Hadamard substitution in the one-qubit polynomial representation

Kao, Lu, Chang and Lu, arXiv:2503.10054v1, §II.A and Figure 1.
-/

@[expose] public section

namespace QatlibQuantumCircuits.QuantumChip25

open MvPolynomial

/-- The two formal basis labels and their amplitudes in the polynomial representation. -/
noncomputable def qubit (a b : ℂ) : MvPolynomial Bool ℂ := C a * X false + C b * X true

/-- Unnormalized Hadamard substitution on the two formal variables from Figure 1. -/
noncomputable def hadamardSub : MvPolynomial Bool ℂ →+* MvPolynomial Bool ℂ :=
  eval₂Hom C fun bit => if bit then X false - X true else X false + X true

/-- The substitution produces the coefficient pair obtained by an unnormalized Hadamard. -/
theorem hadamard_sub_qubit (a b : ℂ) :
    hadamardSub (qubit a b) = qubit (a + b) (a - b) := by
  simp only [hadamardSub, qubit, map_add, map_sub, map_mul, eval₂Hom_C, eval₂Hom_X',
    Bool.false_eq_true, ite_false, ite_true]
  ring

/-- Repeating the unnormalized substitution twice restores both amplitudes with scale two. -/
theorem hadamard_sub_twice (a b : ℂ) :
    hadamardSub (hadamardSub (qubit a b)) = qubit (2 * a) (2 * b) := by
  rw [hadamard_sub_qubit, hadamard_sub_qubit]
  congr 1 <;> ring

end QatlibQuantumCircuits.QuantumChip25
