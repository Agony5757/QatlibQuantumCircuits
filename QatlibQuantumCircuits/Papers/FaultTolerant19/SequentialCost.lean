module

public import Mathlib.Data.Nat.Basic

/-! # T count from the sequential Toffoli cost model

arXiv:1902.01329v2, §IV and Eq. (5).
-/

@[expose] public section

namespace QatlibQuantumCircuits.FaultTolerant19

/-- The sequential design's stated number of logical Toffoli gates. -/
def toffoliCount (n : ℕ) : ℕ := 3 * 2 ^ n - 4

/-- With seven T gates per Toffoli, the sequential count reduces to the
formula displayed in the source. -/
theorem sequential_t_count (n : ℕ) :
    7 * toffoliCount n = 21 * 2 ^ n - 28 := by
  unfold toffoliCount
  omega

/-- At positive address width, the next level doubles the previous
Toffoli count and adds four. -/
theorem next_level_count (n : ℕ) (h : 0 < n) :
    toffoliCount (n + 1) = 2 * toffoliCount n + 4 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
  unfold toffoliCount
  rw [Nat.pow_succ, Nat.pow_succ]
  have hpow : 0 < 2 ^ k := Nat.two_pow_pos k
  omega

end QatlibQuantumCircuits.FaultTolerant19
