module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import QatlibQuantumCircuits.Concepts.Zx.GreenSpider

/-! # A Clifford boundary along an all-green one-wire chain

Lima and Castañeda Medina, arXiv:2504.16004v1, §2, phase pushing.
-/

@[expose] public section

namespace QatlibQuantumCircuits.CliffordSplit25

/-- Adjacent green phases on one wire compose by multiplying their phase factors. -/
theorem green_phase_fuse (a b : ℂ) : Zx.wire a * Zx.wire b = Zx.wire (a * b) := by
  simp only [Zx.wire, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  cases i <;> simp

/-- On an all-green wire, a finite list of phases can be partitioned by any Boolean
Clifford classifier without changing the represented matrix. -/
theorem partition_green_word (isClifford : ℂ → Bool) (word : List ℂ) :
    (word.map Zx.wire).prod =
      ((word.filter isClifford).map Zx.wire).prod *
        ((word.filter (fun a => !isClifford a)).map Zx.wire).prod := by
  have wordEval (phases : List ℂ) : (phases.map Zx.wire).prod = Zx.wire phases.prod := by
    induction phases with
    | nil => simp [Zx.wire]
    | cons a tail ih => simp only [List.map_cons, List.prod_cons, ih, green_phase_fuse]
  simp only [wordEval, green_phase_fuse]
  congr 1
  induction word with
  | nil => simp
  | cons a word ih =>
    cases h : isClifford a <;>
      simp [h, ih, mul_left_comm, mul_assoc]

end QatlibQuantumCircuits.CliffordSplit25
