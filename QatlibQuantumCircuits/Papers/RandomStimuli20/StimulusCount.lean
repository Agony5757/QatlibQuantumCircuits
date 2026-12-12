module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Repeated independent circuit stimuli

Burgholzer, Kueng and Wille, arXiv:2011.07288v1, §§III–IV.
If a stimulus detects a mismatch with some probability, repeated
independent stimuli give a product of miss probabilities.
-/

@[expose] public section

namespace QatlibQuantumCircuits.RandomStimuli20

open scoped BigOperators

/-- The all-miss probability for independent stimuli of identical
detection probability. -/
theorem miss_probability {I : Type*} (trials : Finset I) (rate : ℝ) :
    (∏ _ ∈ trials, (1 - rate)) = (1 - rate) ^ trials.card := by simp

/-- Under independent draws at a fixed detection probability, at
least one detection becomes weakly more likely as the trial count grows. -/
theorem detection_monotone (rate : ℝ) (nonneg : 0 ≤ rate) (leOne : rate ≤ 1) :
    Monotone (fun trials : ℕ => 1 - (1 - rate) ^ trials) := by
  apply monotone_nat_of_le_succ
  intro n
  apply sub_le_sub_left
  rw [pow_succ]
  exact mul_le_of_le_one_right (pow_nonneg (sub_nonneg.mpr leOne) _) (sub_le_self _ nonneg)

/-- In the uniform basis-sampling scheme, the detection probability
is the number of detecting basis labels divided by the basis size. -/
theorem uniform_detection_ratio {I : Type*} [Fintype I]
    (detects : I → Prop) [DecidablePred detects] :
    (∑ i, (if detects i then (1 : ℝ) else 0) / (Fintype.card I : ℝ)) =
      ((Finset.univ.filter detects).card : ℝ) / (Fintype.card I : ℝ) := by
  rw [← Finset.sum_div]
  congr 1
  simp

end QatlibQuantumCircuits.RandomStimuli20
