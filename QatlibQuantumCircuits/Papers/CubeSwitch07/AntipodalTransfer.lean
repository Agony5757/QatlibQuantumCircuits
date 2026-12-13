module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-! Hypercube transport amplitude at the antipodal switching time. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

@[expose] public section

open scoped BigOperators
namespace QatlibQuantumCircuits.CubeSwitch07

/-- The tensor-product kernel at the switching time, with the one-site phase left in. -/
noncomputable def transfer (n : ℕ) (src dst : Fin n → Bool) : ℂ :=
  ∏ i : Fin n, if dst i = !src i then -Complex.I else 0

/-- Given the one-site switching kernel, the tensor product sends every input to its unique
antipode with one factor minus i per coordinate. -/
theorem antipodal_amplitude (n : ℕ) (src : Fin n → Bool) :
    transfer n src (fun i => !src i) = (-Complex.I) ^ n := by
  simp [transfer]

/-- Any mismatch at an output coordinate makes its total amplitude exactly zero. -/
theorem off_antipodal_zero (n : ℕ) (src dst : Fin n → Bool) (i : Fin n)
    (h : dst i ≠ !src i) : transfer n src dst = 0 := by
  unfold transfer
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  exact ite_eq_right h

end QatlibQuantumCircuits.CubeSwitch07
