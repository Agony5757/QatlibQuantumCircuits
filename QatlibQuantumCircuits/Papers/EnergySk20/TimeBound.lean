module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith

/-! # Inverting the speed-limit estimate

The energy-constrained discrimination study arXiv:2006.06659v3, Theorem 3,
Eqs. (S25)–(S27), inverts a bound consisting of a square-root term and a
linear term in the evolution time.
-/

@[expose] public section

namespace QatlibQuantumCircuits.EnergySk20

/-- An upper bound on separation by a square-root and linear function of
time yields the corresponding lower bound on the time to separate. -/
theorem time_lower_bound (a b separation duration : ℝ)
    (ha : 0 ≤ a) (hb : 0 < b) (hsep : 0 ≤ separation) (htime : 0 ≤ duration)
    (estimate : separation ≤ a * Real.sqrt duration + b * duration) :
    ((Real.sqrt (a ^ 2 + 4 * b * separation) - a) / (2 * b)) ^ 2 ≤ duration := by
  have disc : 0 ≤ a ^ 2 + 4 * b * separation :=
    add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) hsep)
  have rootTime := Real.sqrt_nonneg duration
  have rootTimeSq := Real.sq_sqrt htime
  have rootDisc := Real.sqrt_nonneg (a ^ 2 + 4 * b * separation)
  have rootDiscSq := Real.sq_sqrt disc
  have sumNonneg : 0 ≤ a + 2 * b * Real.sqrt duration :=
    add_nonneg ha (mul_nonneg (by linarith) rootTime)
  have multiplied := mul_le_mul_of_nonneg_left estimate (show 0 ≤ 4 * b by linarith)
  have squareBound : (Real.sqrt (a ^ 2 + 4 * b * separation)) ^ 2 ≤
      (a + 2 * b * Real.sqrt duration) ^ 2 := by
    nlinarith [congrArg (fun t : ℝ => 4 * b ^ 2 * t) rootTimeSq]
  have upper := (sq_le_sq₀ rootDisc sumNonneg).1 squareBound
  have belowRoot : a ≤ Real.sqrt (a ^ 2 + 4 * b * separation) :=
    (sq_le_sq₀ ha rootDisc).1 (by nlinarith [mul_nonneg (show 0 ≤ 4 * b by linarith) hsep])
  have fractionNonneg : 0 ≤ (Real.sqrt (a ^ 2 + 4 * b * separation) - a) / (2 * b) :=
    div_nonneg (sub_nonneg.mpr belowRoot) (by linarith)
  have fractionBound : (Real.sqrt (a ^ 2 + 4 * b * separation) - a) / (2 * b) ≤
      Real.sqrt duration := (div_le_iff₀ (by linarith)).2 (by nlinarith)
  exact rootTimeSq ▸ (sq_le_sq₀ fractionNonneg rootTime).2 fractionBound

end QatlibQuantumCircuits.EnergySk20
