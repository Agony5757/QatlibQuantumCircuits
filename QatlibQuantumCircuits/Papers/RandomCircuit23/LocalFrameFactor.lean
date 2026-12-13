module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic

/-! # The local Clifford frame factor by binary support

Heinrich, Kliesch and Roth, arXiv:2212.06181v3, §V and the local Clifford frame after Eq. (25).
-/

@[expose] public section

namespace QatlibQuantumCircuits.RandomCircuit23

open scoped BigOperators

/-- At each site the trivial block contributes one and the adjoint block
contributes the same scalar. The product counts precisely the adjoint sites. -/
theorem local_frame_factor {I : Type*} [Fintype I] (isTrivial : I → Bool) (adjoint : ℝ) :
    (∏ i, if isTrivial i then 1 else adjoint) =
      adjoint ^ (Finset.univ.filter fun i => isTrivial i = false).card := by
  classical
  rw [← Finset.prod_const, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i _
  cases isTrivial i <;> simp

end QatlibQuantumCircuits.RandomCircuit23
