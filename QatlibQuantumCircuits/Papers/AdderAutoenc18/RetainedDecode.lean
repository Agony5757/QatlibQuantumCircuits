module

public import Mathlib.Algebra.Module.Equiv.Basic

/-! # Decode with both residual quantum registers available

arXiv:1807.10643v2, Fig. 2, reversible decoding with retained outputs.
-/

@[expose] public section

namespace QatlibQuantumCircuits.AdderAutoenc18

/-- Apply an operation on the jointly retained output before decoding. -/
def decodeAfter {K V W : Type*} [Semiring K] [AddCommMonoid V] [AddCommMonoid W]
    [Module K V] [Module K W] (encoder : V ≃ₗ[K] W) (operation : W →ₗ[K] W) (input : V) : V :=
  encoder.symm (operation (encoder input))

/-- Without an intervening modification, full-state decoding recovers
every input, including arbitrary superpositions. -/
theorem decode_identity {K V W : Type*} [Semiring K] [AddCommMonoid V] [AddCommMonoid W]
    [Module K V] [Module K W] (encoder : V ≃ₗ[K] W) (input : V) :
    decodeAfter encoder LinearMap.id input = input := by
  simp [decodeAfter]

/-- An intervening linear operation followed by decoding preserves a
particular input precisely when it fixes that input's joint encoded state. -/
theorem retained_state_fixed_iff {K V W : Type*} [Semiring K] [AddCommMonoid V]
    [AddCommMonoid W] [Module K V] [Module K W]
    (encoder : V ≃ₗ[K] W) (operation : W →ₗ[K] W) (input : V) :
    decodeAfter encoder operation input = input ↔
      operation (encoder input) = encoder input := by
  unfold decodeAfter
  constructor
  · intro h
    simpa using congrArg encoder h
  · intro h
    rw [h, encoder.symm_apply_apply]

end QatlibQuantumCircuits.AdderAutoenc18
