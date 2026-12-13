module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! # The exact coherent repeated-rotation model and its quadratic coefficient

Sheldon and collaborators, arXiv:1504.06597v1, Eqs. (1)–(3).
-/

@[expose] public section

namespace QatlibQuantumCircuits.IteratedRb15

open Filter Topology

/-- The coherent relative rotation angle multiplies by the number of repetitions.
The benchmarking signal is obtained from the two conjugate eigenphases. -/
noncomputable def coherentSignal (repetitions error : ℝ) : ℝ :=
  (4 * Real.cos (repetitions * error / 2) ^ 2 - 1) / 3

/-- The one-minus-polarization signal is exactly the squared sine of
the accumulated half angle, with coefficient four thirds. -/
theorem coherent_signal_gap (repetitions error : ℝ) :
    1 - coherentSignal repetitions error = (4 / 3) * Real.sin (repetitions * error / 2) ^ 2 := by
  unfold coherentSignal
  have pythagorean := Real.cos_sq_add_sin_sq (repetitions * error / 2)
  linarith

/-- In the exact unitary repetition model, the coefficient of the
small over-rotation squared is the square of the repetition count divided by three. -/
theorem coherent_quadratic_coefficient (repetitions : ℝ) :
    Tendsto (fun error : ℝ => (1 - coherentSignal repetitions error) / error ^ 2)
      (𝓝[≠] 0) (𝓝 (repetitions ^ 2 / 3)) := by
  let a := repetitions / 2
  have derivative : HasDerivAt (fun t : ℝ => Real.sin (a * t)) a 0 := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (a * (0 : ℝ))).comp 0
      ((hasDerivAt_const (0 : ℝ) a).mul (hasDerivAt_id (0 : ℝ)))
  have sinRatio : Tendsto (fun t : ℝ => Real.sin (a * t) / t) (𝓝[≠] 0) (𝓝 a) := by
    simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using derivative.tendsto_slope_zero
  have scaled : Tendsto (fun t : ℝ => (4 / 3) * (Real.sin (a * t) / t) ^ 2)
      (𝓝[≠] 0) (𝓝 ((4 / 3 : ℝ) * a ^ 2)) := tendsto_const_nhds.mul (sinRatio.pow 2)
  have sameFunction :
      (fun t : ℝ => (1 - coherentSignal repetitions t) / t ^ 2) =
        fun t : ℝ => (4 / 3) * (Real.sin (a * t) / t) ^ 2 := by
    funext t
    have angle : repetitions * t / 2 = a * t := by
      unfold a
      ring
    rw [coherent_signal_gap, angle, div_pow, mul_div_assoc]
  have sameLimit : (4 / 3 : ℝ) * a ^ 2 = repetitions ^ 2 / 3 := by
    unfold a
    ring
  rw [sameFunction, ← sameLimit]
  exact scaled

/-- At two repetitions the coefficient printed in Eq. (3) and the
coefficient of the exact model have distinct values. -/
theorem printed_two_repetitions_differs : (2 * (2 * 2 - 1) / 3 : ℝ) ≠ (2 : ℝ) ^ 2 / 3 := by
  norm_num

end QatlibQuantumCircuits.IteratedRb15
