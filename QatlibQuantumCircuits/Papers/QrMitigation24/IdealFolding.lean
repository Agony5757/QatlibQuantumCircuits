module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Data.List.Basic

/-! # Circuit folding preserves ideal evaluation

arXiv:2403.06340v2, §II, global and local digital folding.
-/

@[expose] public section

namespace QatlibQuantumCircuits.QrMitigation24

/-- Global folding inserts an arbitrary number of inverse/forward pairs. -/
theorem global_fold {G : Type*} [Group G] (u : G) (n : ℕ) :
    u * (u⁻¹ * u) ^ n = u := by simp

/-- Represent a selected local fold by explicit gate labels. -/
def foldedWord {G : Type*} [Group G] (g : G) (n : ℕ) : List G :=
  g :: (List.replicate n [g⁻¹, g]).flatten

/-- The logical operation and the increased gate count both follow from
evaluating the folded subword. -/
theorem local_fold {G : Type*} [Group G] (g : G) (n : ℕ) :
    (foldedWord g n).prod = g ∧ (foldedWord g n).length = 2 * n + 1 := by
  have hPairs : ((List.replicate n [g⁻¹, g]).flatten).prod = 1 ∧
      ((List.replicate n [g⁻¹, g]).flatten).length = 2 * n := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp [List.replicate_succ, ih.1, ih.2]
      omega
  rw [foldedWord, List.prod_cons, hPairs.1, mul_one, List.length_cons, hPairs.2]
  exact ⟨rfl, rfl⟩

end QatlibQuantumCircuits.QrMitigation24
