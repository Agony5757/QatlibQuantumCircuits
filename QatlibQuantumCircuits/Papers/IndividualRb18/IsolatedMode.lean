module

public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Basic.Complex.Basic

/-! # Separating the target phase from an isolated benchmark mode

Onorati, Werner and Eisert, arXiv:1811.11775v2, Eq. (7).
-/

@[expose] public section

namespace QatlibQuantumCircuits.IndividualRb18

/-- On a mode common to the target and twirled error, the two coefficients
appear together in every depth. -/
theorem common_mode_depth {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (target noise : V →ₗ[ℂ] V) (v : V) (phase decay : ℂ)
    (targetMode : target v = phase • v) (noiseMode : noise v = decay • v) (depth : ℕ) :
    (noise.comp target)^[depth] v = (phase * decay) ^ depth • v := by
  induction depth with
  | zero => simp
  | succ depth ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [map_smul, LinearMap.comp_apply, targetMode, noiseMode, smul_smul]
    rw [pow_succ]

/-- Once the target's unit complex phase is known, multiplying by its
conjugate recovers the noise coefficient from the fitted modal factor. -/
theorem isolate_decay (phase decay : ℂ) (unitPhase : star phase * phase = 1) :
    star phase * (phase * decay) = decay := by
  rw [← mul_assoc, unitPhase, one_mul]

end QatlibQuantumCircuits.IndividualRb18
