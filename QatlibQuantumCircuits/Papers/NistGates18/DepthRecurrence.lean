module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

/-! # NIST gate-set depth recurrence

Boone and collaborators, arXiv:1811.01920v1, Eqs. (26)–(29).
-/

@[expose] public section

namespace QatlibQuantumCircuits.NistGates18

/-- The restricted gate-set step on Bloch-diagonal coefficients. -/
noncomputable def nistStep (x y z : ℝ) (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((x * v.1 + z * v.2.2) / 2, (y * v.2.1 + z * v.2.2) / 2,
    (x * v.1 + y * v.2.1) / 2)

/-- At equal noise rates, the exact observable recurrence started at
the identity reduces to the single Clifford decay for every depth. -/
theorem isotropic_depth (p : ℝ) (n : ℕ) :
    (nistStep p p p)^[n] (1, 1, 1) = (p ^ n, p ^ n, p ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ]
    simp only [nistStep, Prod.mk.injEq]
    constructor
    · ring
    constructor <;> ring

/-- The other two exact equal-rate modes have opposite half rates. -/
theorem isotropic_other_modes (p : ℝ) :
    nistStep p p p (1, -1, 0) = (p / 2, -(p / 2), 0) ∧
    nistStep p p p (1, 1, -2) = (-(p / 2), -(p / 2), p) := by
  simp only [nistStep, Prod.mk.injEq]
  constructor <;> constructor <;> first | (constructor <;> ring) | ring

end QatlibQuantumCircuits.NistGates18
