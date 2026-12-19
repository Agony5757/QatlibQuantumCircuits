module

public import QatlibQuantumCircuits.Papers.GreedyCnot22.Permutations
public import QatlibQuantumCircuits.Papers.GreedyCnot22.FastColumn

/-!
# Pivot factors for the tuned LU decomposition

Goubault de Brugière et al., arXiv:2201.06508v1, §4.2. A pivot factor
is the identity except below the diagonal of one column. In characteristic
two it is its own inverse. Later row swaps also act on the previously
recorded columns of the lower factor.
-/

@[expose] public section

namespace QatlibQuantumCircuits.GreedyCnot22

open Finset

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) (ZMod 2)
variable {L M : Matrix (Fin n) (Fin n) (ZMod 2)} {q r c : Fin n} {k : ℕ}

/-- The lower factor has only accumulated columns strictly before k. -/
structure PartialLower (L : Mat) (k : ℕ) : Prop where
  /-- Completed columns have the required triangular shape. -/
  lower : Lower L
  /-- The unprocessed columns agree with the identity. -/
  pending : ∀ j : Fin n, k ≤ j.val → ∀ i, L i j = (1 : Mat) i j

/-- The product of two accumulated lower factors has the same invariant. -/
theorem PartialLower.mul (a : PartialLower L k) (b : PartialLower M k) :
    PartialLower (L * M) k := by
  have formula (i j : Fin n) (le : i ≤ j) : (L * M) i j = M i j := by
    rw [Matrix.mul_apply, sum_eq_single i]
    · rw [a.lower.diag, one_mul]
    · intro t _ ne
      rcases lt_or_gt_of_ne ne with ti | it
      · rw [b.lower.upper t j (ti.trans_le le), mul_zero]
      · rw [a.lower.upper i t it, zero_mul]
    · simp
  refine ⟨⟨fun i j lt => (formula i j lt.le).trans (b.lower.upper i j lt),
    fun i => (formula i i le_rfl).trans (b.lower.diag i)⟩, ?_⟩
  intro j hj i
  calc
    (L * M) i j = (L * (1 : Mat)) i j := by simp only [Matrix.mul_apply, b.pending j hj]
    _ = _ := by rw [mul_one, a.pending j hj]

/-- The elimination matrix at column q, using the subdiagonal bits of M. -/
def pivotFactor (M : Mat) (q : Fin n) : Mat :=
  Matrix.of fun i j => (1 : Mat) i j + if j = q ∧ q < i then M i q else 0

/-- Left multiplication adds the pivot row to the rows with a set bit below it. -/
theorem pivot_action (M B : Mat) (q i j : Fin n) :
    (pivotFactor M q * B) i j = B i j + (if q < i then M i q else 0) * B q j := by
  rw [Matrix.mul_apply]
  simp only [pivotFactor, Matrix.of_apply, add_mul, sum_add_distrib]
  have unit : (∑ t, (1 : Mat) i t * B t j) = B i j := by
    rw [← Matrix.mul_apply, one_mul]
  rw [unit, sum_eq_single q]
  · simp
  · intro t _ ne
    simp [ne]
  · simp

/-- No inversion of a dense matrix is needed to undo this elimination. -/
theorem pivot_involution (M : Mat) (q : Fin n) :
    pivotFactor M q * pivotFactor M q = 1 := by
  ext i j
  rw [pivot_action]
  by_cases eq : j = q
  · subst j
    have cancel : ∀ x : ZMod 2, x + x = 0 := by decide
    simp [pivotFactor, add_assoc, cancel]
  · simp [pivotFactor, eq, Ne.symm eq]

/-- The pivot contributes only its own column to the lower factor. -/
theorem pivot_lower (M : Mat) (q : Fin n) :
    PartialLower (pivotFactor M q) (q.val + 1) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i j lt
    by_cases e : j = q
    · subst j
      simp [pivotFactor, ne_of_lt lt, not_lt_of_ge lt.le]
    · simp [pivotFactor, e, ne_of_lt lt]
  · intro i
    by_cases e : i = q <;> simp [pivotFactor, e]
  · intro j hj i
    have ne : j ≠ q := by omega
    simp [pivotFactor, ne]

/-- The pivot sweep clears the current column without changing the
upper triangular shape of any previous column. -/
theorem pivot_clears (pre : Through M q.val) (one : M q q = 1) :
    Through (pivotFactor M q * M) (q.val + 1) := by
  intro j hj
  rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with e | lt
  · have eq : j = q := Fin.ext e
    subst j
    refine ⟨by simp [pivot_action, one], ?_⟩
    intro i qi
    have cancel : ∀ x : ZMod 2, x + x = 0 := by decide
    simp [pivot_action, one, qi, cancel]
  · obtain ⟨d, z⟩ := pre j lt
    have zero := z q lt
    exact ⟨by simp [pivot_action, zero, d], fun i ji => by simp [pivot_action, zero, z i ji]⟩

/-- Swapping two active wires cannot move a processed wire. -/
theorem swap_before (qr : q ≤ r) {i : Fin n} (hi : i < q) :
    Equiv.swap q r i = i :=
  Equiv.swap_apply_of_ne_of_ne hi.ne (hi.trans_le qr).ne

private theorem swap_later (qr : q ≤ r) {i j : Fin n} (hj : j < q) (ji : j < i) :
    j < Equiv.swap q r i := by
  rw [Equiv.swap_apply_def]
  split_ifs <;> omega

/-- Conjugating L by a row interchange preserves its triangular shape
because both swapped columns are still identity columns. -/
theorem PartialLower.swap (h : PartialLower L q.val) (qr : q ≤ r) :
    PartialLower (perm (Equiv.swap q r) * L * perm (Equiv.swap q r).symm) (q.val + 1) := by
  let σ := Equiv.swap q r
  have formula (i j : Fin n) :
      (perm σ * L * perm σ.symm) i j = L (σ i) (σ j) := by
    rw [mul_perm, perm_mul]
    rfl
  have pending (j : Fin n) (ge : q ≤ j) (i : Fin n) :
      L (σ i) (σ j) = (1 : Mat) i j := by
    have moved : q ≤ σ j := by
      unfold σ
      rw [Equiv.swap_apply_def]
      split_ifs <;> omega
    simp only [h.pending _ moved, Matrix.one_apply, σ.injective.eq_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i j lt
    rw [formula]
    rcases lt_or_ge j q with jq | qj
    · rw [show σ i = i from swap_before qr (lt.trans jq), show σ j = j from swap_before qr jq]
      exact h.lower.upper i j lt
    · rw [pending j qj, Matrix.one_apply_ne lt.ne]
  · intro i
    rw [formula, h.lower.diag]
  · intro j le i
    rw [formula, pending j (by omega)]

/-- Bringing any nonzero active entry into the pivot position preserves
the completed columns. -/
theorem swap_pivot (pre : Through M q.val) (qr : q ≤ r) (qc : q ≤ c)
    (bit : M r c = 1) :
    let B := perm (Equiv.swap q r) * M * perm (Equiv.swap q c)
    Through B q.val ∧ B q q = 1 := by
  intro B
  have formula (i j : Fin n) : B i j = M (Equiv.swap q r i) (Equiv.swap q c j) := by
    unfold B
    rw [mul_perm, perm_mul]
    rfl
  refine ⟨?_, by rw [formula, Equiv.swap_apply_left, Equiv.swap_apply_left, bit]⟩
  intro j lt
  obtain ⟨diag, zero⟩ := pre j lt
  refine ⟨?_, ?_⟩
  · rw [formula, swap_before qr lt, swap_before qc lt, diag]
  · intro i ji
    rw [formula, swap_before qc lt]
    exact zero _ (swap_later qr lt ji)

end QatlibQuantumCircuits.GreedyCnot22
