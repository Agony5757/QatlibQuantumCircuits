module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact survival product and finite additive loss bound. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

@[expose] public section

namespace QatlibQuantumCircuits.HeteroQram25

/-- Recursive no-fault fraction after layers with an error rate and dwell time. -/
noncomputable def survive : List (ℝ × ℕ) → ℝ
  | [] => 1
  | (error, time) :: rest => (1 - error) ^ time * survive rest

/-- The recursive no-fault weights are exactly the product of the per-layer factors for
arbitrary dwell times. -/
theorem survive_product (layers : List (ℝ × ℕ)) :
    survive layers = (layers.map (fun et => (1 - et.1) ^ et.2)).prod := by
  induction layers with
  | nil => rfl
  | cons et rest ih =>
    cases et
    simp [survive, ih]

/-- A product of finite survival fractions is bounded below by one minus the sum of per-layer
losses. -/
theorem finite_loss_bound (missing : List ℝ)
    (h : ∀ x ∈ missing, 0 ≤ x ∧ x ≤ 1) :
    1 - missing.sum ≤ (missing.map fun x => 1 - x).prod := by
  induction missing with
  | nil => simp
  | cons x rest ih =>
    obtain ⟨hx0, hx1⟩ := h x List.mem_cons_self
    have hrest : ∀ y ∈ rest, 0 ≤ y ∧ y ≤ 1 :=
      fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hr : 0 ≤ rest.sum := List.sum_nonneg (fun y hy => (hrest y hy).1)
    have hmul := mul_le_mul_of_nonneg_left (ih hrest) (sub_nonneg.mpr hx1)
    simp only [List.sum_cons, List.map_cons, List.prod_cons]
    nlinarith [mul_nonneg hx0 hr]

/-- For normalized error and suppression parameters in the unit interval, the product of the
squared error and any natural power of the suppression factor is at most one. -/
theorem rate_product_le_one (error scale : ℝ) (exponent : ℕ)
    (he0 : 0 ≤ error) (he1 : error ≤ 1) (hs0 : 0 ≤ scale) (hs1 : scale ≤ 1) :
    error ^ 2 * scale ^ exponent ≤ 1 := by
  exact (mul_le_mul (pow_le_one₀ he0 he1) (pow_le_one₀ hs0 hs1)
    (pow_nonneg hs0 exponent) (by simp : (0 : ℝ) ≤ 1)).trans (by simp)

end QatlibQuantumCircuits.HeteroQram25
