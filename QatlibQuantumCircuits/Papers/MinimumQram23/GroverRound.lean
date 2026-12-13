module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-! # One Grover round on the marked/unmarked amplitudes

arXiv:2301.05122v1, Grover rotation with a prefix-marking query oracle.
-/

@[expose] public section

namespace QatlibQuantumCircuits.MinimumQram23

/-- Apply the marker sign and reflect around the initial normalized
state in the two-dimensional marked/unmarked plane. -/
noncomputable def step (s c : ℝ) (a b : ℝ) : ℝ × ℝ :=
  let proj := -s * a + c * b
  (2 * s * proj + a, 2 * c * proj - b)

/-- The signed target amplitude after one round in the uniform
two-subspace model in terms of its initial amplitudes. -/
theorem marked_amplitude (s c : ℝ) (h : s ^ 2 + c ^ 2 = 1) :
    (step s c s c).1 = s * (3 - 4 * s ^ 2) := by
  unfold step
  dsimp
  linear_combination (2 * s) * h

/-- With initial marked mass p the one-round measured mass is
p times the square of three minus four p. -/
theorem marked_probability (p : ℝ) (h₀ : 0 ≤ p) (h₁ : p ≤ 1) :
    (step (Real.sqrt p) (Real.sqrt (1 - p)) (Real.sqrt p) (Real.sqrt (1 - p))).1 ^ 2 =
      p * (3 - 4 * p) ^ 2 := by
  have hp := Real.sq_sqrt h₀
  have hq := Real.sq_sqrt (sub_nonneg.mpr h₁)
  rw [marked_amplitude _ _ (by rw [hp, hq]; ring), mul_pow, hp]

end QatlibQuantumCircuits.MinimumQram23
