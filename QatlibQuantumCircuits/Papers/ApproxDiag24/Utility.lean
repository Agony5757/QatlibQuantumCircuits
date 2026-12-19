module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Utility, degeneracies and the exact baseline
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ApproxDiag24

def utility (p d : ℝ) := p/d

theorem utility_saving {p q d : ℝ} (hd : 0 < d) (h : p < q) : utility p d < utility q d :=
  (div_lt_div_iff_of_pos_right hd).mpr h

theorem utility_error {p d e : ℝ} (hp : 0 < p) (hd : 0 < d) (h : d < e) :
    utility p e < utility p d := div_lt_div_of_pos_left hp hd h

theorem utility_boundary (d e : ℝ) : utility 0 d = utility 0 e := by simp [utility]

def saving (base current : ℝ) := (base-current)/base

theorem baseline_gap (N C : ℝ) (h : 2 < N) :
    saving N C - saving (N-2) C = 2*C/(N*(N-2)) := by
  have hp : 0 < N := lt_trans (by norm_num) h
  have he := sub_pos.mpr h
  unfold saving
  field_simp
  ring

theorem strict_gap {N C : ℝ} (h : 2 < N) (hc : 0 < C) :
    saving (N-2) C < saving N C := by
  have hp : 0 < N := lt_trans (by norm_num) h
  have he := sub_pos.mpr h
  rw [← sub_pos,baseline_gap _ _ h]
  exact div_pos (mul_pos zero_lt_two hc) (mul_pos hp he)

/-- A literal five percent saving from 256 CNOTs is not an integral count. -/
theorem nominal : ¬ ∃ k : ℕ, 100*k = 5 * 2^8 := by
  rintro ⟨k,h⟩
  norm_num at h
  omega

end QatlibQuantumCircuits.ApproxDiag24
