module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Mul

/-! # Finite paths through two basis changes and an intervening permutation

Demarie, Ouyang and Fitzsimons, arXiv:1612.04914v1, §III, amplitude expansion before (4).
-/

@[expose] public section

namespace QatlibQuantumCircuits.FewBasis17

open scoped BigOperators Matrix

/-- Summing over intermediate labels after a classical permutation gives the composed entry. -/
theorem permuted_path_expansion {X P Y : Type*} [Fintype P]
    (first : Matrix P X ℂ) (second : Matrix Y P ℂ) (perm : Equiv.Perm P) (x : X) (y : Y) :
    (second.submatrix id perm * first) y x =
      ∑ j : P, second y (perm j) * first j x := by
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]

/-- An average of bounded complex path contributions preserves their uniform norm bound. -/
theorem norm_uniform_path_average_le {P : Type*} [Fintype P] [Nonempty P]
    {B : ℝ} (path : P → ℂ) (bound : ∀ j, ‖path j‖ ≤ B) :
    ‖(∑ j, path j) / (Fintype.card P : ℂ)‖ ≤ B := by
  have cardPos : (0 : ℝ) < Fintype.card P := by
    exact_mod_cast Fintype.card_pos (α := P)
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ cardPos]
  calc
    ‖∑ j, path j‖ ≤ ∑ j, ‖path j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : P, B := Finset.sum_le_sum fun j _ => bound j
    _ = B * Fintype.card P := by simp [mul_comm]

end QatlibQuantumCircuits.FewBasis17
