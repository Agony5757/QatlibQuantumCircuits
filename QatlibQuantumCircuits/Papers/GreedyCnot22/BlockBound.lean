module

public import QatlibQuantumCircuits.Papers.GreedyCnot22.BlockCode
import Mathlib.Data.Fintype.Sum

/-!
# A bound valid for every partition of a GreedyGE run

Goubault de Brugière et al., arXiv:2201.06508v1, §3.3, Eqs. (2)–(5).
The accounting follows the actual sequence of chosen pivots. It therefore
does not require independence of the blocks.
-/

@[expose] public section

namespace QatlibQuantumCircuits.GreedyCnot22

open BinaryCircuit Finset

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) (ZMod 2)}
  {ops : List (Fin n × Cnot (Fin n))}
local notation "Event" => Fin n × Cnot (Fin n)

/-- Number of operations with a pivot in [b, b+w). -/
def blockCount (b w : ℕ) : List Event → ℕ
  | [] => 0
  | (q, _) :: tail => (if InBlock b w q then 1 else 0) + blockCount b w tail

private def available (b w : ℕ) (A : Matrix (Fin n) (Fin n) (ZMod 2))
    (x : Charge n b w) : Prop :=
  ∃ B q g, Later A B ∧ Step B q g ∧ InBlock b w q ∧ Pays b w B g x

private theorem accounting (tr : Trace A ops) (b w : ℕ) :
    ∃ S : Finset (Charge n b w), S.card = blockCount b w ops ∧
      ∀ x ∈ S, available b w A x := by
  classical
  induction tr with
  | done => exact ⟨∅, rfl, by simp⟩
  | @cons A q g tail step _ ih =>
    obtain ⟨S, size, can⟩ := ih
    have old : ∀ x ∈ S, available b w A x := by
      intro x hx
      obtain ⟨B, p, f, later, op, win, paid⟩ := can x hx
      exact ⟨B, p, f, .next step later, op, win, paid⟩
    by_cases win : InBlock b w q
    · obtain ⟨x, paid⟩ := step.has_charge win
      have fresh : x ∉ S := by
        intro hx
        obtain ⟨B, p, f, later, op, window, other⟩ := can x hx
        exact step.charge_exclusive paid later op window other
      refine ⟨insert x S, ?_, ?_⟩
      · simp [blockCount, win, card_insert_of_notMem fresh, size, Nat.add_comm]
      · intro y hy
        rcases mem_insert.mp hy with rfl | hy
        · exact ⟨A, q, g, .refl _, step, win, paid⟩
        · exact old _ hy
    · exact ⟨S, by simpa [blockCount, win], old⟩

/-- A block of width w beginning after b columns costs at most n−b+2^w
gates. This gives the estimate of Eq. (3) without the duplicate-row premise. -/
theorem Trace.block_bound (tr : Trace A ops) (b w : ℕ) :
    blockCount b w ops ≤ n - b + 2^w := by
  obtain ⟨S, size, _⟩ := accounting tr b w
  rw [← size]
  simpa only [Charge, Fintype.card_sum, Fintype.card_fin, Fintype.card_fun, ZMod.card]
    using card_le_univ S

/-- Counts on adjacent intervals add exactly, including empty intervals. -/
theorem block_split (b k w : ℕ) (ops : List Event) :
    blockCount b (k + w) ops = blockCount b k ops + blockCount (b + k) w ops := by
  induction ops with
  | nil => simp [blockCount]
  | cons e tail ih =>
    obtain ⟨q, g⟩ := e
    simp only [blockCount, ih]
    split_ifs <;> unfold InBlock at * <;> omega

/-- All recorded pivots have in-range indices. -/
theorem block_all (ops : List Event) : blockCount 0 n ops = ops.length := by
  induction ops with
  | nil => rfl
  | cons e tail ih =>
    obtain ⟨q, g⟩ := e
    simp [blockCount, InBlock, ih, Nat.add_comm]

/-- The cumulative number of active rows plus the charge for each
block, expressed directly in terms of the remaining column widths. -/
def partitionCost : List ℕ → ℕ
  | [] => 0
  | w :: ws => ws.sum + w + 2^w + partitionCost ws

private theorem block_empty (b : ℕ) (os : List Event) : blockCount b 0 os = 0 := by
  induction os with
  | nil => rfl
  | cons f _ ih =>
    obtain ⟨q, g⟩ := f
    have hn : ¬InBlock b 0 q := by unfold InBlock; omega
    simp [blockCount, ih, hn]

private theorem bound_suffix (tr : Trace A ops) (ws : List ℕ) (b : ℕ)
    (size : b + ws.sum = n) : blockCount b ws.sum ops ≤ partitionCost ws := by
  induction ws generalizing b with
  | nil => simp [block_empty, partitionCost]
  | cons w ws ih =>
    simp only [List.sum_cons] at size
    rw [List.sum_cons, block_split, partitionCost]
    have bound := tr.block_bound b w
    exact Nat.add_le_add (by omega) (ih (b + w) (by omega))

/-- The GreedyGE gate count is bounded by the sum of the active-row counts
and the sizes of the binary alphabets, for *any* partition into blocks. -/
theorem Trace.partition_bound (tr : Trace A ops) (ws : List ℕ) (size : ws.sum = n) :
    ops.length ≤ partitionCost ws := by
  have h := bound_suffix tr ws 0 (by omega)
  rwa [size, block_all] at h

end QatlibQuantumCircuits.GreedyCnot22
