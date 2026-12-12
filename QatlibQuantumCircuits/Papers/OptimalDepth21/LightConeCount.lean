module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card

/-! # The light-cone count behind the circuit-depth bound

The optimal-depth study arXiv:2108.06150v3, Appendix A, proof of Theorem 3,
uses that each node of a two-qubit-gate layer has at most two predecessors.
-/

@[expose] public section

namespace QatlibQuantumCircuits.OptimalDepth21

/-- On a common type of wire labels, take the union of the predecessor
sets of the selected wires. -/
def predecessorLayer {Wire : Type*} [DecidableEq Wire]
    (predecessors : Wire → Finset Wire) (layer : Finset Wire) : Finset Wire :=
  layer.biUnion predecessors

/-- Passing through one two-predecessor layer at most doubles the number
of selected wire labels. -/
theorem predecessorLayer_card {Wire : Type*} [DecidableEq Wire]
    (predecessors : Wire → Finset Wire) (layer : Finset Wire)
    (two : ∀ wire, (predecessors wire).card ≤ 2) :
    (predecessorLayer predecessors layer).card ≤ 2 * layer.card := by
  calc
    _ ≤ ∑ wire ∈ layer, (predecessors wire).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ layer, (2 : ℕ) := Finset.sum_le_sum fun wire _ => two wire
    _ = _ := by simp [mul_comm]

/-- A backward light cone grows by at most a factor `2 ^ depth` after
`depth` two-predecessor layers. -/
theorem lightCone_card {Wire : Type*} [DecidableEq Wire]
    (cone : ℕ → Finset Wire) (preds : ℕ → Wire → Finset Wire)
    (step : ∀ level, cone (level + 1) = predecessorLayer (preds level) (cone level))
    (two : ∀ level wire, (preds level wire).card ≤ 2) (depth : ℕ) :
    (cone depth).card ≤ 2 ^ depth * (cone 0).card := by
  induction depth with
  | zero => simp
  | succ k ih =>
      rw [step k]
      calc
        _ ≤ 2 * (cone k).card := predecessorLayer_card _ _ (two k)
        _ ≤ 2 * (2 ^ k * (cone 0).card) := Nat.mul_le_mul_left 2 ih
        _ = _ := by rw [pow_succ' (2 : ℕ) k, mul_assoc]

/-- Counting wire occurrences by layer, from level zero through level
`depth`, gives a total bounded by `2 ^ (depth + 1)` times the initial width. -/
theorem lightCone_total_card {Wire : Type*} [DecidableEq Wire]
    (cone : ℕ → Finset Wire) (preds : ℕ → Wire → Finset Wire)
    (step : ∀ level, cone (level + 1) = predecessorLayer (preds level) (cone level))
    (two : ∀ level wire, (preds level wire).card ≤ 2) (depth : ℕ) :
    (∑ level ∈ Finset.range (depth + 1), (cone level).card) ≤
      2 ^ (depth + 1) * (cone 0).card := by
  induction depth with
  | zero => simp [two_mul]
  | succ k ih =>
      rw [Finset.sum_range_succ]
      calc
        _ ≤ 2 ^ (k + 1) * (cone 0).card + 2 ^ (k + 1) * (cone 0).card :=
          Nat.add_le_add ih (lightCone_card cone preds step two (k + 1))
        _ = _ := by rw [pow_succ (2 : ℕ) (k + 1), Nat.mul_right_comm, Nat.mul_two]

end QatlibQuantumCircuits.OptimalDepth21
