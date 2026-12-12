module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Data.Fintype.Pi

/-! # Norm bound for independent residual products

Wallman, arXiv:1703.09835v4, Theorem 4, Eqs. (28) and (39)–(40).
-/

@[expose] public section

namespace QatlibQuantumCircuits.GateDepRb18

open scoped BigOperators

/-- For any depth, the expected norm of the ordered residual product is bounded
by the product of the expected single-step norms under independent sampling. -/
theorem independent_residual_norm_le {G A : Type*} [Fintype G] [NormedRing A] [NormOneClass A]
    (depth : ℕ) (weight : Fin depth → G → ℝ) (residual : Fin depth → G → A)
    (nonnegative : ∀ i g, 0 ≤ weight i g) :
    (∑ word : Fin depth → G, (∏ i, weight i (word i)) *
      ‖(List.ofFn fun i => residual i (word i)).prod‖) ≤
        ∏ i, ∑ g, weight i g * ‖residual i g‖ := by
  classical
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_le_sum fun word _ => ?_
  rw [Finset.prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ => nonnegative i _)
  simpa only [List.map_ofFn, List.prod_ofFn, Function.comp_apply] using
    (List.norm_prod_le (List.ofFn fun i => residual i (word i)))

/-- If each cycle has the same mean residual norm, the product bound is a power. -/
theorem identical_residual_norm_le {G A : Type*} [Fintype G] [NormedRing A] [NormOneClass A]
    (depth : ℕ) (weight : G → ℝ) (residual : G → A) (nonnegative : ∀ g, 0 ≤ weight g) :
    (∑ word : Fin depth → G, (∏ i, weight (word i)) *
      ‖(List.ofFn fun i => residual (word i)).prod‖) ≤
        (∑ g, weight g * ‖residual g‖) ^ depth := by
  simpa using independent_residual_norm_le depth (fun _ => weight) (fun _ => residual)
    (fun _ g => nonnegative g)

end QatlibQuantumCircuits.GateDepRb18
