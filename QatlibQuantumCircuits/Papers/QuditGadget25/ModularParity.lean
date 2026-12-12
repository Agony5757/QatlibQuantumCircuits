module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Transvection

/-! # Transporting a qudit phase gadget through a modular SUM gate

Yang et al., arXiv:2504.12710v1, §3.1 and the modular parity definition
in §3.2. The scalar is the weight on a controlled modular addition.
-/

@[expose] public section

namespace QatlibQuantumCircuits.QuditGadget25

open scoped Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A modular SUM gate updates the control coefficient of a phase parity when
moving the phase gadget to the other side of the gate. -/
theorem sum_transport {d : ℕ} (control target : I) (k : ZMod d) (r x : I → ZMod d) :
    r ⬝ᵥ (Matrix.transvection target control k *ᵥ x) =
      (Function.update r control (r control + k * r target)) ⬝ᵥ x := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  congr 1
  have transpose : (Matrix.transvection target control k)ᵀ = Matrix.transvection control target k := by
    simp [Matrix.transvection, Matrix.transpose_single]
  rw [transpose, Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.single_mulVec]
  funext i
  by_cases eq : i = control
  · subst i
    simp
  · simp [eq]

end QatlibQuantumCircuits.QuditGadget25
