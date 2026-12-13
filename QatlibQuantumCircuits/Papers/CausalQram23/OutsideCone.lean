module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith

/-! # Exponential envelope outside a causal cone

arXiv:2307.13460v1, Proposition III.1 and Eq. (5), positive decay coefficient.
-/

@[expose] public section

namespace QatlibQuantumCircuits.CausalQram23

/-- The exponential envelope in the stated Lieb–Robinson bound after
absorbing the nonexponential weights into a prefactor. -/
noncomputable def envelope (scale decay speed distance time : ℝ) : ℝ :=
  scale * Real.exp (-decay * (distance - speed * |time|))

/-- At any nonnegative distance beyond the velocity cone, the envelope
is bounded by its corresponding exponential margin. -/
theorem outside_cone_bound (scale decay speed distance time margin : ℝ)
    (hs : 0 ≤ scale) (hd : 0 ≤ decay) (h : speed * |time| + margin ≤ distance) :
    envelope scale decay speed distance time ≤ scale * Real.exp (-decay * margin) := by
  apply mul_le_mul_of_nonneg_left _ hs
  apply Real.exp_le_exp.2
  have ht : margin ≤ distance - speed * |time| := by linarith
  exact mul_le_mul_of_nonpos_left ht (neg_nonpos.mpr hd)

/-- Increasing the distance by a fixed amount multiplies the
envelope by the exponential of the additional decay. -/
theorem margin_factor (scale decay speed distance time extra : ℝ) :
    envelope scale decay speed (distance + extra) time =
      envelope scale decay speed distance time * Real.exp (-decay * extra) := by
  unfold envelope
  rw [show -decay * (distance + extra - speed * |time|) =
       -decay * (distance - speed * |time|) + -decay * extra by ring,
    Real.exp_add, mul_assoc]

end QatlibQuantumCircuits.CausalQram23
