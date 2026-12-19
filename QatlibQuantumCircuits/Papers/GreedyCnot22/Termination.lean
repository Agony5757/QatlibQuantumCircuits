module

public import QatlibQuantumCircuits.Papers.GreedyCnot22.FirstPivot
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Termination and the per-row budget of GreedyGE

Goubault de Brugière et al., arXiv:2201.06508v1, §3.1, Eq. (1) and
Algorithm 1. A row has one remaining credit for every column from its
leftmost one up to, but excluding, its diagonal. A gate loses at least
the pivot credit and increases no other row's budget.
-/

@[expose] public section

namespace QatlibQuantumCircuits.GreedyCnot22

open BinaryCircuit Finset

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) (ZMod 2)
local notation "Event" => Fin n × Cnot (Fin n)
variable {A : Matrix (Fin n) (Fin n) (ZMod 2)} {q : Fin n} {g : Cnot (Fin n)}

/-- Columns still chargeable to a particular target row in Eq. (1). -/
def remaining (A : Mat) (i : Fin n) : Finset (Fin n) :=
  univ.filter fun c => c < i ∧ ∃ t ≤ c, A i t = 1

/-- Total available credits for the current matrix. -/
def potential (A : Mat) : ℕ := ∑ i, (remaining A i).card

/-- A step changes no row except its target. -/
theorem Step.other (_h : Step A q g) {i : Fin n} (hne : i ≠ g.target) :
    (g.parity * A) i = A i := by
  rw [Cnot.parity_mul]
  exact Matrix.updateRow_ne hne

/-- Every credit lost is permanent. The pivot credit is always lost. -/
theorem Step.decreases (h : Step A q g) :
    remaining (g.parity * A) g.target ⊂ remaining A g.target := by
  have live : q ∈ remaining A g.target :=
    mem_filter.mpr ⟨mem_univ _, h.pivot.2.2.2, q, le_rfl, h.pivot.2.1⟩
  have future : ∀ c ∈ remaining (g.parity * A) g.target, q < c := by
    intro c hc
    obtain ⟨t, ht, bit⟩ := (mem_filter.mp hc).2.2
    exact lt_of_not_ge fun le => zero_ne_one ((h.clears t (ht.trans le)).symm.trans bit)
  constructor
  · intro c hc
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2.1, q,
      (future c hc).le, h.pivot.2.1⟩
  · intro sub
    exact lt_irrefl q (future q (sub live))

/-- The sum of row credits strictly decreases for the selected pair. -/
theorem Step.potential_lt (h : Step A q g) : potential (g.parity * A) < potential A := by
  apply sum_lt_sum _ ⟨g.target, mem_univ _, card_lt_card h.decreases⟩
  intro i _
  by_cases eq : i = g.target
  · subst i
    exact (card_lt_card h.decreases).le
  · simp only [remaining, h.other eq, le_refl]

/-- An Algorithm 1 run records the pivot column and the gate at each
iteration. The terminal matrix is exactly the identity. -/
inductive Trace : Mat → List Event → Prop
  | done : Trace 1 []
  | cons {A : Mat} {q : Fin n} {g : Cnot (Fin n)} {tail : List Event}
      (step : Step A q g) (rest : Trace (g.parity * A) tail) : Trace A ((q, g) :: tail)

/-- For every input satisfying the invariant, Algorithm 1 reaches the identity.
The empty register and the identity matrix require no selector calls. -/
theorem trace_exists (ht : Lower A) : ∃ ops, Trace A ops := by
  suffices ∀ fuel : ℕ, ∀ M : Mat, Lower M → potential M ≤ fuel → ∃ ops, Trace M ops from
    this (potential A) A ht le_rfl
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro M lower budget
    by_cases done : M = 1
    · subst M
      exact ⟨[], .done⟩
    obtain ⟨p, f, step⟩ := step_exists lower done
    obtain ⟨tail, rest⟩ := ih _ (step.potential_lt.trans_le budget) _ step.next_lower le_rfl
    exact ⟨_, .cons step rest⟩

variable {ops : List (Fin n × Cnot (Fin n))}

/-- Erase the pivot annotations to obtain the time-ordered elimination word. -/
def eliminationWord (ops : List Event) : List (Cnot (Fin n)) := ops.map Prod.snd

/-- Correctness of the exact selector trace and its reversed synthesis. -/
theorem Trace.correct (tr : Trace A ops) :
    circuitParity (eliminationWord ops) * A = 1 ∧
    circuitParity (eliminationWord ops).reverse = A := by
  suffices done : circuitParity (eliminationWord ops) * A = 1 from
    ⟨done, reverse_synthesizes _ A done⟩
  induction tr with
  | done => simp [eliminationWord, circuitParity]
  | @cons A q g tail _ _ ih =>
    have he : circuitParity (eliminationWord ((q, g) :: tail)) =
        circuitParity (eliminationWord tail) * g.parity := by simp [eliminationWord, circuitParity]
    rw [he, mul_assoc, ih]

/-- Each iteration accounts for one CNOT and spends at least one credit. -/
theorem Trace.length_le (tr : Trace A ops) : ops.length ≤ potential A := by
  induction tr with
  | done => exact Nat.zero_le _
  | cons step _ ih =>
    rw [List.length_cons]
    exact Nat.succ_le_of_lt (ih.trans_lt step.potential_lt)

/-- Count precisely the operations addressed to a particular row. -/
theorem Trace.row_budget (tr : Trace A ops) (i : Fin n) :
    ((ops.map fun e => e.2.target).count i) ≤ (remaining A i).card := by
  induction tr with
  | done => simp
  | @cons A q g tail step _ ih =>
    by_cases e : i = g.target
    · subst i
      simp only [List.map_cons, List.count_cons_self]
      exact Nat.succ_le_of_lt (ih.trans_lt (card_lt_card step.decreases))
    · simpa [List.count_cons, Ne.symm e, remaining, step.other e] using ih

/-- Eq. (1) in zero-based indexing, for the leftmost one in a given row. -/
theorem Trace.row_bound (tr : Trace A ops) {i k : Fin n} (ki : k ≤ i)
    (left : ∀ c < k, A i c = 0) :
    ((ops.map fun e => e.2.target).count i) ≤ i.val - k.val := by
  apply (tr.row_budget i).trans
  let index : Fin n → ℕ := fun c => c.val - k.val
  have le (c : Fin n) (hc : c ∈ remaining A i) : k ≤ c := by
    obtain ⟨t, ht, bit⟩ := (mem_filter.mp hc).2.2
    exact le_of_not_gt fun lt => zero_ne_one ((left t (ht.trans_lt lt)).symm.trans bit)
  have emb : Set.InjOn index (remaining A i) := by
    intro c hc d hd eq
    have := le c hc
    have := le d hd
    unfold index at eq
    omega
  have sub : (remaining A i).image index ⊆ range (i.val - k.val) := by
    intro j hj
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hj
    have := le c hc
    have := (mem_filter.mp hc).2.1
    rw [mem_range]
    unfold index
    omega
  simpa only [card_image_of_injOn emb, card_range] using card_le_card sub

end QatlibQuantumCircuits.GreedyCnot22
