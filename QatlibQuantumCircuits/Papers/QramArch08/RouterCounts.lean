module

public import Mathlib.Data.Nat.Basic

/-! # Full and used switches in bucket-brigade addressing

Giovannetti, Lloyd and Maccone, arXiv:0807.4994v2, §I, bucket-brigade protocol and Fig. 2.
-/

@[expose] public section

namespace QatlibQuantumCircuits.QramArch08

/-- A full binary tree has one root and two smaller router subtrees. -/
def routers : ℕ → ℕ
  | 0 => 0
  | depth + 1 => 1 + routers depth + routers depth

/-- The number of installed routers is one less than the number of leaves. -/
theorem installed_count (depth : ℕ) : routers depth + 1 = 2 ^ depth := by
  induction depth with
  | zero => decide
  | succ n ih =>
    simp only [routers]
    rw [Nat.pow_succ]
    omega

/-- Any one address path uses one switch per level. Its length is
bounded by the installed router count. -/
theorem path_count_le (address : List Bool) : address.length ≤ routers address.length := by
  induction address with
  | nil => decide
  | cons bit tail ih =>
    simp only [List.length_cons, routers]
    omega

end QatlibQuantumCircuits.QramArch08
