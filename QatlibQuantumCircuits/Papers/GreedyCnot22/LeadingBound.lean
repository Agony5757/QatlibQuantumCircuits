module

public import QatlibQuantumCircuits.Papers.GreedyCnot22.Partition
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
# A uniform leading coefficient without fractional block widths

Goubault de Brugière et al., arXiv:2201.06508v1, §3.3, pp. 11–12.
For each positive integer t, the coefficient 1 + 1/t works beyond an
explicit threshold. Using the strict upper bound floor(log₂ n) + 1
on the logarithm gives a slightly stronger integral statement.
-/

@[expose] public section

namespace QatlibQuantumCircuits.GreedyCnot22

open BinaryCircuit

private theorem coefficient (t : ℕ) :
    t * (3 * t + 1 + 1)^2 ≤ (3 * t + 1)^2 * (t + 1) := by
  calc
    _ ≤ t * (3 * t + 1 + 1)^2 + (3 * t^2 + 3 * t + 1) := Nat.le_add_right _ _
    _ = _ := by ring

private theorem combine {n k m L t : ℕ} (K : 0 < k) (B : ℕ) (e : B = 3 * t + 1)
    (hL : B * L ≤ (B + 1) * k)
    (hm : B * (k * m) ≤ (B + 1) * n^2) :
    t * L * m ≤ (t + 1) * n^2 := by
  have bp : 0 < B := by omega
  have mul : 0 < B^2 * k := Nat.mul_pos (Nat.pow_pos bp) K
  apply Nat.le_of_mul_le_mul_left _ mul
  calc
    _ = t * (B * L) * (B * (k * m)) := by ring
    _ ≤ t * ((B + 1) * k) * ((B + 1) * n^2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left t hL) hm
    _ = (t * (B + 1)^2) * k * n^2 := by ring
    _ ≤ (B^2 * (t + 1)) * k * n^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by rw [e]; exact coefficient t))
    _ = _ := by ring

/-- The worst-case upper bound is uniform in the input matrix. The right
side, after division by t and the upper integer logarithm, has leading
coefficient 1+1/t for twice the triangular count. No divisibility condition
or fractional block width is required. -/
theorem leading_bound (t : ℕ) (ht : 0 < t) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ {A : Matrix (Fin n) (Fin n) (ZMod 2)}
      {ops : List (Fin n × Cnot (Fin n))}, Trace A ops →
      t * (Nat.log 2 n + 1) * (2 * ops.length) ≤ (t + 1) * n^2 := by
  let B := 3 * t + 1
  let p := 9 * B
  refine ⟨2 ^ (p + B * (p + 1)), ?_⟩
  intro n hn A ops tr
  have nz : n ≠ 0 := ne_of_gt (lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) hn)
  have large := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  let k := Nat.log 2 n - p
  have size : k + p = Nat.log 2 n := by omega
  have hpos : 0 < k := by
    have aux : 0 < B * (p + 1) := Nat.mul_pos (by unfold B; omega) (Nat.succ_pos _)
    omega
  have le : k ≤ n := (Nat.sub_le _ _).trans (Nat.log_le_self _ _)
  have factor : B * (9 * 2^k) ≤ n := by
    calc
      _ = 2^k * p := by unfold p; ring
      _ ≤ 2^k * 2^p := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
      _ = 2^(Nat.log 2 n) := by rw [← pow_add, size]
      _ ≤ n := Nat.pow_log_le_self _ nz
  apply combine hpos B rfl
  · rw [← size]
    have extra : B * (p + 1) ≤ k := by omega
    rw [Nat.add_assoc, Nat.mul_add, Nat.add_mul B 1 k, Nat.one_mul]
    exact Nat.add_le_add_left extra _
  · calc
      _ ≤ B * (n^2 + 9 * 2^k * n) := Nat.mul_le_mul_left _ (tr.rounded_bound hpos le)
      _ = B * n^2 + (B * (9 * 2^k)) * n := by ring
      _ ≤ B * n^2 + n * n := Nat.add_le_add_left (Nat.mul_le_mul_right _ factor) _
      _ = _ := by ring

/-- In the comparison of the displayed overhead terms in Eqs. (6)–(7),
the factor 4/k is smaller than 2 exactly above width two. This formulation
cross-multiplies by a positive common scale. -/
theorem overhead_comparison {k scale : ℕ} (pos : 0 < scale) :
    4 * scale < 2 * scale * k ↔ 2 < k := by
  rw [show 4 * scale = 2 * scale * 2 by ring]
  exact Nat.mul_lt_mul_left (Nat.mul_pos (by decide) pos)

end QatlibQuantumCircuits.GreedyCnot22
