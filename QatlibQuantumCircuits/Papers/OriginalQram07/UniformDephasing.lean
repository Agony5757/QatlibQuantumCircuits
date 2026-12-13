module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-! # Fidelity factor for uniform dephased address sectors

Giovannetti, Lloyd and Maccone, arXiv:0708.1879v2, fanout address discussion and Fig. 1.
-/

@[expose] public section

open scoped BigOperators

namespace QatlibQuantumCircuits.OriginalQram07

/-- In the uniform address model the squared contributions of the
2^k orthogonal sectors sum to the dephasing factor 2^(-k). -/
theorem uniform_sector_factor (k : ℕ) :
    (∑ _ : Fin (2 ^ k), ((1 : ℝ) / (2 : ℝ) ^ k) ^ 2) = ((1 : ℝ) / 2) ^ k := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  rw [div_pow, one_pow]
  have hd : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp
  rw [← mul_pow]
  norm_num

end QatlibQuantumCircuits.OriginalQram07
