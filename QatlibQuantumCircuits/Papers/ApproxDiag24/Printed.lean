module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.Distance

/-!
# Two diagonal entries invalidate the literal square and the dimension-free cap
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ApproxDiag24

open Complex

def pair (b : Bool) : ℂ := if b then I else 1

theorem pair_unit : UnitEntries pair ∧ UnitEntries (-pair) := by
  constructor <;> intro b <;> cases b <;> simp [pair]

theorem printed_zero : printedSq pair (-pair) = 0 ∧ pair ≠ -pair := by
  constructor
  · simp [printedSq,pair,sub_neg_eq_add,← two_mul,I_sq]
  · intro h
    have he := congrFun h false
    norm_num [pair] at he

theorem opposite {ι : Type*} [Fintype ι] {v : ι → ℂ} (hv : UnitEntries v) :
    diagonalErrorSq v (-v) = Fintype.card ι := by
  unfold UnitEntries at hv
  simp [diagonalErrorSq,sub_neg_eq_add,← two_mul,hv]

theorem dimension_factor :
    euclidean pair (-pair) = Real.sqrt 2 ∧ 1 < euclidean pair (-pair) ∧ error pair (-pair) = 1 := by
  have e : diagonalErrorSq pair (-pair) = 2 := by simpa using opposite pair_unit.1
  simp [euclidean,error,meanSq,e]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),Real.sqrt_nonneg (2 : ℝ)]

end QatlibQuantumCircuits.ApproxDiag24
