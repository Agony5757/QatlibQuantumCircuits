module

public import Mathlib.Data.Bool.Basic

/-! # Data-independent controlled cell actions on QRAM basis labels

arXiv:2512.12999v3, Eq. (3), Lemma 2.3 and Corollary 2.4.
-/

@[expose] public section

namespace QatlibQuantumCircuits.UniversalQram25

/-- Address, output, and memory registers of the universal basis lookup. -/
structure Basis (A W : Type*) where
  address : A
  output : W → Bool
  memory : A → W → Bool

/-- The one-cell controlled flip leaves the address and configuration
registers available as controls for all subsequent cells. -/
def cell {A W : Type*} [DecidableEq A] [DecidableEq W] (a : A) (j : W)
    (s : Basis A W) : Basis A W :=
  { s with
    output := fun k => Bool.xor (s.output k)
      (decide (s.address = a) && s.memory a j && decide (k = j)) }

/-- Any two cells give the same basis map in either order, because both
control masks depend only on registers neither can change. -/
theorem cells_commute {A W : Type*} [DecidableEq A] [DecidableEq W]
    (a b : A) (j k : W) (s : Basis A W) :
    cell a j (cell b k s) = cell b k (cell a j s) := by
  unfold cell
  congr 1
  funext t
  exact Bool.xor_right_comm _ _ _

/-- Applying the same cell twice always restores the original basis state. -/
theorem cell_involutive {A W : Type*} [DecidableEq A] [DecidableEq W]
    (a : A) (j : W) (s : Basis A W) :
    cell a j (cell a j s) = s := by
  cases s with
  | mk i output memory =>
    unfold cell
    congr 1
    funext t
    rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

end QatlibQuantumCircuits.UniversalQram25
