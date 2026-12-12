module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

/-! # The depolarizing readout error under repeated randomized pulses

Knill and collaborators, arXiv:0707.0963v1, §II, the depolarizing expression for p_l.
-/

@[expose] public section

namespace QatlibQuantumCircuits.KnillRb07

/-- A fully randomized Pauli branch has error probability one half. -/
noncomputable def noiseStep (depolarized errorProbability : ℝ) : ℝ :=
  (1 - depolarized) * errorProbability + depolarized / 2

/-- Each depolarizing pulse multiplies the centered readout contrast by
its probability of retaining the prior state. -/
theorem centered_noise_step (depolarized errorProbability : ℝ) :
    1 - 2 * noiseStep depolarized errorProbability =
      (1 - depolarized) * (1 - 2 * errorProbability) := by
  unfold noiseStep
  ring

/-- A fixed preparation and readout error followed by depth many identical pulse
steps gives the form for the randomized error probability in the source. -/
theorem repeated_pulse_error (fixed pulse : ℝ) (depth : ℕ) :
    (noiseStep pulse)^[depth] (fixed / 2) =
      (1 - (1 - fixed) * (1 - pulse) ^ depth) / 2 := by
  induction depth with
  | zero => simp
  | succ depth ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ]
    unfold noiseStep
    ring

end QatlibQuantumCircuits.KnillRb07
