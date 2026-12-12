module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.ZMod.Basic

/-! # Linear cancellation with a dirty register

Low, Kliuchnikov and Schaeffer, arXiv:1812.00954v2, Appendix C, proof of
Theorem 2 after Eq. (32). Addition of binary values implements XOR.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DirtyT18

/-- Applying the two evaluations in the source cancels an arbitrary dirty
offset because the output is binary and the evaluated map is linear. -/
theorem cancel_dirty {Input Output : Type*}
    (transform : (Input → ZMod 2) →ₗ[ZMod 2] (Output → ZMod 2))
    (input dirty : Input → ZMod 2) :
    transform (input + dirty) + transform dirty = transform input := by
  have opposite : transform dirty + transform dirty = 0 := by
    ext i
    change transform dirty i + transform dirty i = 0
    rw [← two_mul]
    rw [show (2 : ZMod 2) = 0 from by decide, zero_mul]
  rw [map_add, add_assoc, opposite, add_zero]

/-- With a pre-existing output, the net action is to add the clean
transform to that output. -/
theorem dirty_accumulate {Input Output : Type*}
    (transform : (Input → ZMod 2) →ₗ[ZMod 2] (Output → ZMod 2))
    (input dirty : Input → ZMod 2) (output : Output → ZMod 2) :
    (output + transform (input + dirty)) + transform dirty = output + transform input := by
  rw [add_assoc, cancel_dirty transform input dirty]

end QatlibQuantumCircuits.DirtyT18
