module

public import QatlibQuantumCircuits.Papers.GreedyCnot22.Pairing

/-!
# Executing a precomputed FastGreedyGE column pass

Goubault de Brugière et al., arXiv:2201.06508v1, §§3.2 and 4.1.
The previous columns are upper triangular with a unit diagonal.
Only the rows at or below the current diagonal participate in a pass.
-/

@[expose] public section

namespace QatlibQuantumCircuits.GreedyCnot22

open BinaryCircuit Finset

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) (ZMod 2)
variable {A : Matrix (Fin n) (Fin n) (ZMod 2)} {q : Fin n}
  {s r : Finset (Fin n)} {gs : List (Cnot (Fin n))}

/-- Columns with index below k are upper triangular with diagonal one. -/
def Through (A : Mat) (k : ℕ) : Prop :=
  ∀ c : Fin n, c.val < k → A c c = 1 ∧ ∀ i, c < i → A i c = 0

/-- Candidate rows in the outer loop of Algorithm 2. -/
def oneRows (A : Mat) (q : Fin n) : Finset (Fin n) :=
  univ.filter fun i => q ≤ i ∧ A i q = 1

/-- The remaining columns inspected by the recursive partition. -/
def suffixCols (q : Fin n) : List (Fin n) := (univ.filter fun c => q < c).sort

/-- Row operations wholly in the active suffix preserve every previous column. -/
theorem Through.step (h : Through A q.val) {g : Cnot (Fin n)}
    (hc : q ≤ g.control) (ht : q ≤ g.target) : Through (g.parity * A) q.val := by
  intro c lt
  have cq : c < q := lt
  obtain ⟨diag, zero⟩ := h c lt
  rw [Cnot.parity_mul]
  refine ⟨by rw [Matrix.updateRow_ne (cq.trans_le ht).ne]; exact diag, ?_⟩
  intro i ci
  by_cases e : i = g.target
  · subst i
    simp only [Matrix.updateRow_self, Pi.add_apply, zero _ ci, zero _ (cq.trans_le hc), zero_add]
  · rw [Matrix.updateRow_ne e, zero _ ci]

private theorem oneRows_step {g : Cnot (Fin n)}
    (hc : g.control ∈ oneRows A q) (ht : g.target ∈ oneRows A q) :
    oneRows (g.parity * A) q = (oneRows A q).erase g.target := by
  have hc1 := (mem_filter.mp hc).2.2
  have ht1 := (mem_filter.mp ht).2.2
  have add : (1 : ZMod 2) + 1 = 0 := by decide
  ext i
  rw [Cnot.parity_mul]
  by_cases e : i = g.target
  · subst i
    simp [oneRows, ht1, hc1, add]
  · simp [oneRows, e]

/-- The candidate set after execution is exactly the set of survivors. -/
theorem Pairs.execute (pairs : Pairs s gs r) (pre : Through A q.val)
    (candidates : s = oneRows A q) :
    Through (circuitParity gs * A) q.val ∧ oneRows (circuitParity gs * A) q = r := by
  induction pairs generalizing A with
  | nil => simp [circuitParity, pre, candidates]
  | @cons s r gs g lt hc ht tail ih =>
    subst s
    have step := pre.step (g := g) (mem_filter.mp hc).2.1 (mem_filter.mp ht).2.1
    have cp : circuitParity (g :: gs) = circuitParity gs * g.parity := by simp [circuitParity]
    rw [cp, mul_assoc]
    exact ih step (oneRows_step hc ht).symm

/-- A precomputed pass preserves the lower triangular invariant on triangular inputs. -/
theorem Pairs.lower (pairs : Pairs s gs r) (ht : Lower A) :
    Lower (circuitParity gs * A) := by
  induction pairs generalizing A with
  | nil => simpa [circuitParity]
  | @cons s r gs g lt _ _ _ ih =>
    obtain ⟨upper, diag, _⟩ := greedy_step A lt ht.upper ht.diag
    rw [show circuitParity (g :: gs) = circuitParity gs * g.parity by simp [circuitParity],
      mul_assoc]
    exact ih ⟨upper, diag⟩

/-- Invertibility and the previous passes separate all active one-rows on
the remaining columns. Thus the recursive selector needs no extra sentinel. -/
theorem column_plan (pre : Through A q.val) (inv : IsUnit A) :
    ∃ gs r, SelectAll A (suffixCols q) (oneRows A q) gs r := by
  apply select_all_exists
  intro i hi j hj suffix
  obtain ⟨qi, bi⟩ := (mem_filter.mp hi).2
  obtain ⟨qj, bj⟩ := (mem_filter.mp hj).2
  have same : A i = A j := by
    funext c
    rcases lt_trichotomy c q with lt | e | gt
    · exact ((pre c lt).2 i (lt.trans_le qi)).trans ((pre c lt).2 j (lt.trans_le qj)).symm
    · subst c
      exact bi.trans bj.symm
    · exact suffix c (by simp [suffixCols, gt])
  let N : Mat := ↑inv.unit⁻¹
  have right : A * N = 1 := inv.unit.mul_inv
  by_contra ne
  have eq : (A * N) i = (A * N) j := by
    rw [Matrix.mul_apply_eq_vecMul, Matrix.mul_apply_eq_vecMul A N j, same]
  rw [right] at eq
  exact one_ne_zero ((Matrix.one_apply_eq i).symm.trans
    ((congrFun eq i).trans (Matrix.one_apply_ne (Ne.symm ne))))

/-- A complete planned pass clears its column and uses exactly one fewer
CNOT than the number of active ones. -/
theorem SelectAll.clear (plan : SelectAll A (suffixCols q) (oneRows A q) gs r)
    (pre : Through A q.val) (pivot : A q q = 1) :
    Through (circuitParity gs * A) (q.val + 1) ∧
      gs.length + 1 = (oneRows A q).card ∧ r = {q} := by
  obtain ⟨pairs, small⟩ := plan.valid
  have hq : q ∈ oneRows A q := by simp [oneRows, pivot]
  have qr := pairs.keep_min hq (fun j hj => (mem_filter.mp hj).2.1)
  have eq : r = {q} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr qr)
    (by simpa using small)).symm
  subst r
  obtain ⟨old, last⟩ := pairs.execute pre rfl
  refine ⟨?_, by simpa using pairs.count, rfl⟩
  intro c hc
  rcases (Nat.lt_succ_iff.mp hc).eq_or_lt with e | lt
  · have ce : c = q := Fin.ext e
    subst c
    have qbit := (mem_filter.mp (show q ∈ oneRows (circuitParity gs * A) q by simp [last])).2.2
    refine ⟨qbit, ?_⟩
    intro i qi
    apply (show ∀ x : ZMod 2, x ≠ 1 → x = 0 by decide)
    intro bit
    have hi : i ∈ oneRows (circuitParity gs * A) q :=
      mem_filter.mpr ⟨mem_univ _, qi.le, bit⟩
    rw [last, mem_singleton] at hi
    exact qi.ne hi.symm
  · exact old c lt

end QatlibQuantumCircuits.GreedyCnot22
