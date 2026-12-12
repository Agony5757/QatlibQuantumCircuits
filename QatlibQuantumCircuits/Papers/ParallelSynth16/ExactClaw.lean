module

public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! # Exact meet-in-the-middle claw criterion

Di Matteo and Mosca, arXiv:1606.07413v2, §3, Eqs. (1)–(5).
-/

@[expose] public section

namespace QatlibQuantumCircuits.ParallelSynth16

/-- Evaluate a word in execution order, with the latest gate multiplying on the left. -/
def run {G : Type*} [Group G] (word : List G) : G :=
  word.reverse.prod

/-- An exact claw against the inverse suffix gives exactly a synthesis of the target. -/
theorem claw_iff {G : Type*} [Group G] (front back : List G) (target : G) :
    run front = (run back)⁻¹ * target ↔ run (front ++ back) = target := by
  have compose : run (front ++ back) = run back * run front := by
    simp [run, List.reverse_append]
  rw [compose, eq_inv_mul_iff_mul_eq]

/-- A genuine circuit yields an exact claw for every split point. -/
theorem split_claw {G : Type*} [Group G] (word : List G) (split : ℕ) :
    run (word.take split) = (run (word.drop split))⁻¹ * run word := by
  rw [claw_iff, List.take_append_drop]

end QatlibQuantumCircuits.ParallelSynth16
