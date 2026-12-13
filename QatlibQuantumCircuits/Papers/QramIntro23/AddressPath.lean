module

public import Mathlib.Data.Bool.Basic
public import Mathlib.Data.Nat.Basic

/-! # Most-significant-bit-first addressing in a binary QRAM tree

arXiv:2305.01178v1, bucket-brigade example and Fig. 3.
-/

@[expose] public section

namespace QatlibQuantumCircuits.QramIntro23

/-- Interpret a route as its leaf index, with the earliest direction
choosing the lower or upper half of the leaf range. -/
def routeIndex : List Bool → ℕ
  | [] => 0
  | bit :: tail => bit.toNat * 2 ^ tail.length + routeIndex tail

/-- An address of width n reaches a leaf in the range of a full tree of depth n. -/
theorem route_in_bounds (bits : List Bool) : routeIndex bits < 2 ^ bits.length := by
  induction bits with
  | nil => decide
  | cons bit tail ih =>
    cases bit <;> simp [routeIndex, Nat.pow_succ, Nat.mul_two] <;> omega

/-- Distinct directions at a fixed width specify distinct leaf indices. -/
theorem route_injective_same_width (left right : List Bool)
    (hWidth : left.length = right.length) (hRoute : routeIndex left = routeIndex right) :
    left = right := by
  induction left generalizing right with
  | nil => cases right <;> simp_all
  | cons bit tail ih =>
    cases right with
    | nil => simp at hWidth
    | cons bit' tail' =>
      have hLen : tail.length = tail'.length := by simpa using hWidth
      have hl := route_in_bounds tail
      have hr := route_in_bounds tail'
      rw [← hLen] at hr
      cases bit <;> cases bit' <;> simp [routeIndex, ← hLen] at hRoute
      · rw [ih tail' hLen hRoute]
      · omega
      · omega
      · rw [ih tail' hLen hRoute]

end QatlibQuantumCircuits.QramIntro23
