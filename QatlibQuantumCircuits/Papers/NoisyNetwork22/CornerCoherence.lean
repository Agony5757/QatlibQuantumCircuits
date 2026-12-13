module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic

/-! # Multiplicative dephasing of a two-branch coherence block

arXiv:2210.13494v2, noise model and GHZ coherence entries.
-/

@[expose] public section

namespace QatlibQuantumCircuits.NoisyNetwork22

/-- Effective two-branch GHZ dephasing preserves populations and
multiplies the corner coherence by the given scalar. -/
def dephase (factor : ℂ) (m : Matrix Bool Bool ℂ) : Matrix Bool Bool ℂ :=
  fun i j => if i = j then m i j else factor * m i j

/-- Applying two independent dephasing factors in succession multiplies
their off-diagonal factors and preserves both populations. -/
theorem dephase_composition (first second : ℂ) (m : Matrix Bool Bool ℂ) :
    dephase second (dephase first m) = dephase (second * first) m := by
  ext i j
  by_cases h : i = j
  · simp [dephase, h]
  · simp [dephase, h, mul_assoc]

/-- Iterating the same reduced dephasing map has the exact depth power. -/
theorem dephase_iterated (factor : ℂ) (n : ℕ) (m : Matrix Bool Bool ℂ) :
    (dephase factor)^[n] m = dephase (factor ^ n) m := by
  induction n with
  | zero =>
    ext i j
    by_cases h : i = j <;> simp [dephase, h]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, dephase_composition, pow_succ']

end QatlibQuantumCircuits.NoisyNetwork22
