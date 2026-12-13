module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.Ring

/-! # Two-call symmetric and antisymmetric output branches

arXiv:2503.13832v2, §II B and Fig. 2.
-/

@[expose] public section

namespace QatlibQuantumCircuits.QramFilter25

/-- The two scalar ancilla outcome amplitudes after the recombination. -/
noncomputable def outcomeAmplitudes (a b : ℂ) : ℂ × ℂ := ((a + b) / 2, (a - b) / 2)

/-- The two outcomes together carry the average squared mass, before
conditioning on the selected outcome. -/
theorem total_outcome_mass (a b : ℂ) :
    Complex.normSq (outcomeAmplitudes a b).1 + Complex.normSq (outcomeAmplitudes a b).2 =
      (Complex.normSq a + Complex.normSq b) / 2 := by
  simp [outcomeAmplitudes, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im]
  ring

/-- Equal branches give the original amplitude in the retained outcome
and zero in the other outcome. -/
theorem matching_branches (a : ℂ) : outcomeAmplitudes a a = (a, 0) := by
  simp [outcomeAmplitudes]
  ring

end QatlibQuantumCircuits.QramFilter25
