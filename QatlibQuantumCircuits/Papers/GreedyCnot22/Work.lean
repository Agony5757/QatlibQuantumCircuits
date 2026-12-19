module

public import QatlibQuantumCircuits.Papers.GreedyCnot22.FastRun
import Mathlib.Tactic.Ring

/-!
# Matrix-entry work of the two selectors

Goubault de Brugière et al., arXiv:2201.06508v1, §§3.1–3.2. Charge one
bit inspection to partition one row at one column. A row XOR costs n
binary additions. Each full identity comparison costs at most n² reads.
These counts concern matrix accesses and XORs, not measured running times.
-/

@[expose] public section

namespace QatlibQuantumCircuits.GreedyCnot22

open BinaryCircuit Finset

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) (ZMod 2)
local notation "Rows" => Finset (Fin n)
local notation "Event" => Fin n × Cnot (Fin n)

/-- Read one bit per surviving row at each split of SelectRowOperation. -/
def scanReads (A : Mat) : List (Fin n) → Rows → ℕ
  | [], _ => 0
  | c :: cs, s => if s.card ≤ 2 then 0 else s.card + scanReads A cs (splitRows A c s)

/-- Read both branch subtrees for SelectAllRowOperations. -/
def treeReads (A : Mat) : List (Fin n) → Rows → ℕ
  | [], _ => 0
  | c :: cs, s => if s.card ≤ 1 then 0 else s.card +
      (treeReads A cs (s.filter fun i => ¬ A i c = 1) +
       treeReads A cs (s.filter fun i => A i c = 1))

/-- One scan uses at most one inspection per row and column. -/
theorem scan_reads_bound (A : Mat) (cs : List (Fin n)) (s : Rows) :
    scanReads A cs s ≤ cs.length * s.card := by
  induction cs generalizing s with
  | nil => simp [scanReads]
  | cons c cs ih =>
    rw [scanReads, List.length_cons, Nat.succ_mul, Nat.add_comm]
    split
    · exact Nat.zero_le _
    · have sub : splitRows A c s ⊆ s := by
        simp only [splitRows]
        split <;> exact filter_subset _ _
      exact Nat.add_le_add_right ((ih _).trans (Nat.mul_le_mul_left _ (card_le_card sub))) _

/-- Both recursive branches together inspect at most the rectangular
area of the candidate-by-suffix submatrix. -/
theorem tree_reads_bound (A : Mat) (cs : List (Fin n)) (s : Rows) :
    treeReads A cs s ≤ cs.length * s.card := by
  induction cs generalizing s with
  | nil => simp [treeReads]
  | cons c cs ih =>
    rw [treeReads, List.length_cons, Nat.succ_mul, Nat.add_comm]
    split
    · exact Nat.zero_le _
    · apply Nat.add_le_add_right
      apply (Nat.add_le_add (ih _) (ih _)).trans
      rw [← Nat.mul_add, Nat.add_comm, card_filter_add_card_filter_not]

/-- In a valid single-pair trace, account for each selector, full identity
test, and target row XOR, including the final successful identity test. -/
def scanWork : Mat → List Event → ℕ
  | _, [] => n^2
  | A, (_, g) :: tail =>
    n^2 + scanReads A univ.sort univ + n + scanWork (g.parity * A) tail

/-- The original outer loop takes polynomially many operations in this
entry model, without a block-size assumption. -/
theorem Trace.work_bound {A : Matrix (Fin n) (Fin n) (ZMod 2)}
    {ops : List (Fin n × Cnot (Fin n))} (tr : Trace A ops) :
    scanWork A ops ≤ n^2 + (n^2 + n^2 + n) * n^2 := by
  have basic : scanWork A ops ≤ n^2 + (n^2 + n^2 + n) * ops.length := by
    induction tr with
    | done => simp [scanWork]
    | @cons A q g ops _ _ ih =>
      have h : scanReads A univ.sort univ ≤ n^2 := by
        have est := scan_reads_bound A (univ.sort (· ≤ ·)) univ
        rw [Finset.length_sort, card_univ, Fintype.card_fin] at est
        simpa only [pow_two] using est
      rw [scanWork, List.length_cons, Nat.mul_succ]
      omega
  have cost : potential A ≤ n^2 := by
    calc
      _ ≤ ∑ _ : Fin n, n := sum_le_sum fun i _ => by
        simpa using card_le_univ (remaining A i)
      _ = _ := by simp [pow_two]
  exact basic.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (tr.length_le.trans cost)) _)

/-- The fast selector scans one suffix rectangle per pivot even if that
column has many ones. The bound is uniform in the intermediate matrices. -/
theorem fast_scan_bound (stage : Fin n → Mat) :
    (∑ q, treeReads (stage q) (suffixCols q) (oneRows (stage q) q)) ≤ n^3 := by
  calc
    _ ≤ ∑ _ : Fin n, n^2 := by
      apply sum_le_sum
      intro q _
      apply (tree_reads_bound _ _ _).trans
      rw [pow_two]
      apply Nat.mul_le_mul
      · simp only [suffixCols, length_sort]
        simpa using card_le_univ (univ.filter fun c : Fin n => q < c)
      · simpa using card_le_univ (oneRows (stage q) q)
    _ = _ := by simp [pow_succ, Nat.mul_comm]

end QatlibQuantumCircuits.GreedyCnot22
