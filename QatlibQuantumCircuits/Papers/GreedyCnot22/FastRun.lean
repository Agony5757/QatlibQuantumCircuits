module

public import QatlibQuantumCircuits.Papers.GreedyCnot22.PivotRepair
public import QatlibQuantumCircuits.Papers.GreedyCnot22.Termination

/-!
# A full FastGreedyGE run on triangular and general inputs

Goubault de Brugière et al., arXiv:2201.06508v1, §§3.2 and 4.1.
Only the pivot adjustments are counted as extra gates. We include the
trivial last pass, proved empty in `last_pass_empty`. The matrix and the
list of gates are threaded through every pass in execution order.
-/

@[expose] public section

namespace QatlibQuantumCircuits.GreedyCnot22

open BinaryCircuit GraphCnot23 Finset
open scoped Matrix

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) (ZMod 2)
local notation "Word" => List (Cnot (Fin n))

/-- An execution beginning at column k. The natural-number result counts
the single-gate adjustments separately from the elimination pairs. -/
inductive FastRun : ℕ → Mat → Word → ℕ → Mat → Prop
  | done (A : Mat) : FastRun n A [] 0 A
  | pass {A U : Mat} {q : Fin n} {adj gs ws : Word} {r : Finset (Fin n)} {extra : ℕ}
      (pivot : Adjust A q adj)
      (plan : SelectAll (circuitParity adj * A) (suffixCols q)
        (oneRows (circuitParity adj * A) q) gs r)
      (next : FastRun (q.val + 1) (circuitParity gs * (circuitParity adj * A)) ws extra U) :
      FastRun q.val A (adj ++ gs ++ ws) (adj.length + extra) U

variable {A U : Matrix (Fin n) (Fin n) (ZMod 2)}
  {k e : ℕ} {gs : List (Cnot (Fin n))}

/-- Existence of all column passes follows from invertibility. The number
of remaining columns decreases independently of pivot tie breaking. -/
theorem fast_run_exists (inv : IsUnit A) (pre : Through A k) (hk : k ≤ n) :
    ∃ gs e U, FastRun k A gs e U := by
  suffices ∀ t : ℕ, ∀ (k : ℕ) (M : Mat), k + t = n →
      IsUnit M → Through M k → ∃ gs e U, FastRun k M gs e U from
    this (n - k) k A (by omega) inv pre
  intro t
  induction t with
  | zero =>
    intro k M size _ _
    simp only [Nat.add_zero] at size
    rw [size]
    exact ⟨_, _, _, .done M⟩
  | succ t ih =>
    intro k M size hM processed
    let q : Fin n := ⟨k, by omega⟩
    obtain ⟨adj, ha⟩ := adjust_exists (q := q) processed hM
    obtain ⟨old, pivot, _⟩ := ha.correct processed
    have haunit := (word_unit adj).mul hM
    obtain ⟨us, r, plan⟩ := column_plan old haunit
    have next := (plan.clear old pivot).1
    obtain ⟨ws, price, U, tail⟩ := ih (q.val + 1) _ (by simp [q]; omega)
      ((word_unit us).mul haunit) next
    exact ⟨_, _, _, .pass ha plan tail⟩

/-- Every permitted choice produces an upper triangular matrix, costs
at most one pivot adjustment per remaining column, and represents exactly
the stated sequence of row operations. -/
theorem FastRun.correct (run : FastRun k A gs e U) (pre : Through A k) :
    circuitParity gs * A = U ∧ Through U n ∧ e + k ≤ n := by
  induction run with
  | done => simp [circuitParity, pre]
  | pass pivot plan _ ih =>
    obtain ⟨old, one, cost, _⟩ := pivot.correct pre
    obtain ⟨eq, shape, bound⟩ := ih (plan.clear old one).1
    refine ⟨?_, shape, by omega⟩
    rw [circuitParity_append, circuitParity_append, mul_assoc, mul_assoc, eq]

/-- Algorithm 2 on a triangular input never needs an adjustment and
preserves the lower triangular invariant until the last column. -/
theorem FastRun.lower (run : FastRun k A gs e U) (ht : Lower A) :
    Lower U ∧ e = 0 := by
  induction run with
  | done => exact ⟨ht, rfl⟩
  | @pass A U q adj gs ws r e pivot plan next ih =>
    have he : adj = [] := by
      cases pivot with
      | ready => rfl
      | add zero _ _ _ => exact (one_ne_zero ((ht.diag q).symm.trans zero)).elim
    subst adj
    have hnext : Lower (circuitParity gs * (circuitParity [] * A)) :=
      plan.valid.1.lower (by simpa [circuitParity])
    simpa using ih hnext

/-- The output of the triangular fast algorithm is the identity. -/
theorem FastRun.triangular (run : FastRun 0 A gs e U) (ht : Lower A) :
    U = 1 ∧ e = 0 ∧ circuitParity gs.reverse = A := by
  obtain ⟨done, upper, _⟩ := run.correct (by simp [Through])
  obtain ⟨lower, free⟩ := run.lower ht
  have unit : U = 1 := by
    ext i j
    rcases lt_trichotomy i j with lt | eq | gt
    · exact (lower.upper i j lt).trans (Matrix.one_apply_ne lt.ne).symm
    · subst j
      simp [lower.diag]
    · exact ((upper j j.isLt).2 i gt).trans (Matrix.one_apply_ne gt.ne.symm).symm
  exact ⟨unit, free, reverse_synthesizes _ _ (done.trans unit)⟩

/-- For every triangular input the fast algorithm has an execution.
All executions need zero extra pivots and compile to the given map. -/
theorem fast_triangular (ht : Lower A) :
    ∃ gs, FastRun 0 A gs 0 1 ∧ circuitParity gs.reverse = A := by
  obtain ⟨ops, slow⟩ := trace_exists ht
  have inv : IsUnit A := slow.correct.2 ▸ word_unit (eliminationWord ops).reverse
  obtain ⟨gs, e, U, run⟩ := fast_run_exists inv (by simp [Through]) (Nat.zero_le n)
  obtain ⟨eq, free, done⟩ := run.triangular ht
  rw [eq, free] at run
  exact ⟨_, run, done⟩

/-- Use the transpose to implement any upper triangular matrix by a
lower triangular run with every CNOT direction exchanged. -/
theorem fast_upper (shape : Through U n) :
    ∃ us, FastRun 0 Uᵀ us 0 1 ∧ circuitParity (us.map dual) = U := by
  have ht : Lower Uᵀ := ⟨fun i j lt => (shape i i.isLt).2 j lt,
    fun i => (shape i i.isLt).1⟩
  obtain ⟨us, run, eq⟩ := fast_triangular ht
  exact ⟨us, run, by rw [dual_parity, eq, Matrix.transpose_transpose]⟩

/-- The modified first pass plus an ordinary triangular pass implements
any invertible input, with at most n pivot adjustments in the first pass. -/
theorem fast_general (inv : IsUnit A) :
    ∃ gs e U us, FastRun 0 A gs e U ∧ e ≤ n ∧ Through U n ∧ FastRun 0 Uᵀ us 0 1 ∧
      circuitParity (us.map dual ++ gs.reverse) = A ∧
      (us.map dual ++ gs.reverse).length = us.length + gs.length := by
  obtain ⟨gs, e, U, run⟩ := fast_run_exists inv (by simp [Through]) (Nat.zero_le n)
  obtain ⟨eq, shape, bound⟩ := run.correct (by simp [Through])
  obtain ⟨us, second, top⟩ := fast_upper shape
  refine ⟨gs, e, U, us, run, by simpa, shape, second, ?_, by simp⟩
  rw [circuitParity_append, top, ← eq, ← mul_assoc, circuitParity_rev_mul, one_mul]

end QatlibQuantumCircuits.GreedyCnot22
