module

public import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
public import Mathlib.Data.Nat.Basic

/-! # Binary dependency depth for carry lookahead

Wang and collaborators, arXiv:2405.02523v1, discussion of parallel prefix depth.
-/

@[expose] public section

namespace QatlibQuantumCircuits.OptToffoli24

/-- The binary combine structure for a target carry expression. -/
inductive Cone where
  | input
  | merge (left right : Cone)

/-- Number of input occurrences in the binary dependency tree. -/
def Cone.inputs : Cone → ℕ
  | .input => 1
  | .merge left right => left.inputs + right.inputs

/-- Number of combine layers on the longest path from an input. -/
def Cone.depth : Cone → ℕ
  | .input => 0
  | .merge left right => max left.depth right.depth + 1

/-- A depth-d binary combine tree has at most 2^d input occurrences. -/
theorem inputs_le_two_pow_depth (tree : Cone) : tree.inputs ≤ 2 ^ tree.depth := by
  induction tree with
  | input => decide
  | merge left right hl hr =>
    have hleft : 2 ^ left.depth ≤ 2 ^ max left.depth right.depth :=
      Nat.pow_le_pow_right (by decide) (le_max_left _ _)
    have hright : 2 ^ right.depth ≤ 2 ^ max left.depth right.depth :=
      Nat.pow_le_pow_right (by decide) (le_max_right _ _)
    simp only [Cone.inputs, Cone.depth]
    omega

/-- A balanced dependency structure at a chosen number of layers. -/
def balanced : ℕ → Cone
  | 0 => .input
  | d + 1 => .merge (balanced d) (balanced d)

/-- Balanced binary composition reaches the depth capacity exactly. -/
theorem balanced_capacity (d : ℕ) :
    (balanced d).depth = d ∧ (balanced d).inputs = 2 ^ d := by
  induction d with
  | zero => decide
  | succ d ih =>
    simp [balanced, Cone.depth, Cone.inputs, ih.1, ih.2, Nat.pow_succ, Nat.mul_two]

end QatlibQuantumCircuits.OptToffoli24
