module

public import QatlibQuantumCircuits.Papers.GreedyCnot22.FastColumn
public import QatlibQuantumCircuits.Papers.GraphCnot23.EdgeWords

/-!
# Supplying a missing pivot for a general invertible matrix

Goubault de Brugière et al., arXiv:2201.06508v1, §4.1. A zero diagonal
entry forces a one below it. An eligible row can therefore be chosen to
maximize the number of cleared ones strictly to the right of the pivot.
-/

@[expose] public section

namespace QatlibQuantumCircuits.GreedyCnot22

open BinaryCircuit Finset

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) (ZMod 2)
variable {A : Matrix (Fin n) (Fin n) (ZMod 2)} {q : Fin n} {gs : List (Cnot (Fin n))}

private theorem inverse_prefix {N : Mat} (inv : N * A = 1) (pre : Through A q.val)
    (j : Fin n) (lt : j < q) : N q j = 0 := by
  have wf : WellFounded ((· < ·) : Fin n → Fin n → Prop) := wellFounded_lt
  induction j using wf.induction with
  | h j ih =>
    obtain ⟨diag, zeros⟩ := pre j lt
    have eq : (N * A) q j = N q j := by
      rw [Matrix.mul_apply, sum_eq_single j]
      · rw [diag, mul_one]
      · intro k _ ne
        rcases lt_or_gt_of_ne ne with kj | jk
        · rw [ih k kj (kj.trans lt), zero_mul]
        · rw [zeros _ jk, mul_zero]
      · simp
    rw [inv, Matrix.one_apply_ne lt.ne.symm] at eq
    exact eq.symm

/-- The unprocessed suffix of the current column contains a one. This
uses the actual inverse and the triangular shape of earlier columns. -/
theorem Through.nonempty (pre : Through A q.val) (inv : IsUnit A) :
    (oneRows A q).Nonempty := by
  let N : Mat := ↑inv.unit⁻¹
  have left : N * A = 1 := inv.unit.inv_val
  by_contra empty
  have eq : (N * A) q q = 0 := by
    rw [Matrix.mul_apply]
    apply sum_eq_zero
    intro j _
    rcases lt_or_ge j q with lt | ge
    · rw [inverse_prefix left pre j lt, zero_mul]
    · have no : A j q ≠ 1 := fun h => empty ⟨j, mem_filter.mpr ⟨mem_univ _, ge, h⟩⟩
      rw [(show ∀ x : ZMod 2, x ≠ 1 → x = 0 by decide) _ no, mul_zero]
  rw [left, Matrix.one_apply_eq] at eq
  exact one_ne_zero eq

/-- How many right-hand ones in row q a candidate row j will cancel. -/
def clearedOnRight (A : Mat) (q j : Fin n) : ℕ :=
  (univ.filter fun c => q < c ∧ A q c = 1 ∧ A j c = 1).card

/-- Do nothing at a unit pivot. Otherwise use a single eligible maximizing
row, breaking ties arbitrarily among the maximizers. -/
inductive Adjust (A : Mat) (q : Fin n) : List (Cnot (Fin n)) → Prop
  | ready (one : A q q = 1) : Adjust A q []
  | add {j : Fin n} (zero : A q q = 0) (lt : q < j) (bit : A j q = 1)
      (best : ∀ i ∈ oneRows A q, clearedOnRight A q i ≤ clearedOnRight A q j) :
      Adjust A q [⟨j, q, lt.ne.symm⟩]

/-- The best of the available rows always exists when an adjustment is needed. -/
theorem adjust_exists (pre : Through A q.val) (inv : IsUnit A) :
    ∃ gs, Adjust A q gs := by
  by_cases one : A q q = 1
  · exact ⟨_, .ready one⟩
  obtain ⟨j, hj, best⟩ := exists_max_image _ (clearedOnRight A q) (pre.nonempty inv)
  obtain ⟨le, bit⟩ := (mem_filter.mp hj).2
  have lt : q < j := lt_of_le_of_ne le (fun e => one (e.symm ▸ bit))
  exact ⟨_, .add ((show ∀ x : ZMod 2, x ≠ 1 → x = 0 by decide) _ one) lt bit best⟩

/-- One extra CNOT suffices, preserves the earlier columns and supplies
the required unit pivot. A triangular input uses no correction at all. -/
theorem Adjust.correct (h : Adjust A q gs) (pre : Through A q.val) :
    Through (circuitParity gs * A) q.val ∧ (circuitParity gs * A) q q = 1 ∧
      gs.length ≤ 1 ∧ (Lower A → gs = []) := by
  cases h with
  | ready one => simp [circuitParity, pre, one]
  | @add j zero lt bit best =>
    let g : Cnot (Fin n) := ⟨j, q, lt.ne.symm⟩
    have act : circuitParity [g] = g.parity := by simp [circuitParity]
    rw [act]
    refine ⟨pre.step lt.le le_rfl, ?_, by simp, ?_⟩
    · rw [Cnot.parity_mul]
      simp [g, zero, bit]
    · intro lower
      exact (one_ne_zero ((lower.diag q).symm.trans zero)).elim

/-- The last pass needs neither a pivot adjustment nor an elimination gate. -/
theorem last_pass_empty (pre : Through A q.val) (inv : IsUnit A) (last : q.val + 1 = n)
    {adj : List (Cnot (Fin n))} (h : Adjust A q adj)
    {r : Finset (Fin n)}
    (sel : SelectAll (circuitParity adj * A) (suffixCols q)
      (oneRows (circuitParity adj * A) q) gs r) : adj = [] ∧ gs = [] := by
  obtain ⟨j, hj⟩ := pre.nonempty inv
  obtain ⟨qj, bit⟩ := (mem_filter.mp hj).2
  have e : j = q := by omega
  subst j
  have empty : adj = [] := by
    cases h with
    | ready => rfl
    | add zero _ _ _ => exact (zero_ne_one (zero.symm.trans bit)).elim
  subst adj
  simp only [circuitParity, List.reverse_nil, List.map_nil, List.prod_nil, one_mul] at sel
  have eq : oneRows A q = {q} := by
    ext j
    simp [oneRows]
    constructor
    · rintro ⟨le, _⟩
      omega
    · rintro rfl
      exact ⟨le_rfl, bit⟩
  have size := (sel.clear pre bit).2.1
  rw [eq, card_singleton] at size
  exact ⟨rfl, List.length_eq_zero_iff.mp (by omega)⟩

end QatlibQuantumCircuits.GreedyCnot22
