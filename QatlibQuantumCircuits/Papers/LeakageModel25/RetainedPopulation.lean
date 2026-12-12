module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp

/-! # Retention and postselection with no seepage

Chen and Baldwin, arXiv:2502.00154v2, Table I and §IV C.
-/

@[expose] public section

namespace QatlibQuantumCircuits.LeakageModel25

/-- The no-return model multiplies computational population by retention
with each application. -/
theorem retention_power (retention initial : ℝ) (depth : ℕ) :
    (fun p => retention * p)^[depth] initial = retention ^ depth * initial := by
  induction depth with
  | zero => simp
  | succ depth ih => rw [Function.iterate_succ_apply', ih, pow_succ', mul_assoc]

/-- Normalizing the no-seepage computational survival by the retained
population converts the signal to the ratio of the two powers. -/
theorem postselected_survival (dimension decay retention : ℝ) (depth : ℕ)
    (hd : dimension ≠ 0) (ht : retention ≠ 0) :
    ((dimension - 1) / dimension * decay ^ depth + retention ^ depth / dimension) /
      retention ^ depth =
      (dimension - 1) / dimension * (decay / retention) ^ depth + 1 / dimension := by
  rw [div_pow]
  field_simp

end QatlibQuantumCircuits.LeakageModel25
