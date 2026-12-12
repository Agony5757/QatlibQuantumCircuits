module

public import Mathlib.Analysis.Complex.Basic

/-! # A two-component phase obstruction

The sparse mixed-state synthesis article arXiv:2403.19172v2, Theorem 1,
relies on the relative phase of nonzero components in a superposition.
The two coordinates here represent independent basis directions.
-/

@[expose] public section

namespace QatlibQuantumCircuits.SparseMixed24

/-- Flipping the phase of just one of two nonzero components gives a vector
that cannot be recovered by a single common scalar. -/
theorem component_flip_not_global (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    ¬∃ phase : ℂ, a = phase * (-a) ∧ b = phase * b := by
  rintro ⟨phase, first, second⟩
  have phaseOne : phase = 1 := mul_right_cancel₀ hb (by simpa using second.symm)
  rw [phaseOne, one_mul] at first
  have doubled : 2 * a = 0 := by
    calc
      _ = a + a := two_mul a
      _ = -a + a := congrArg (fun z => z + a) first
      _ = 0 := neg_add_cancel a
  exact ha ((mul_eq_zero.mp doubled).resolve_left two_ne_zero)

end QatlibQuantumCircuits.SparseMixed24
