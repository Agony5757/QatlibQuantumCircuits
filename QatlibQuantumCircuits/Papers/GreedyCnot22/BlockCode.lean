module

public import QatlibQuantumCircuits.Papers.GreedyCnot22.Progress
public import Mathlib.Data.Fintype.Pi

/-!
# Counting GreedyGE steps in an arbitrary block of columns

Goubault de Brugière et al., arXiv:2201.06508v1, §3.3, Eq. (3).
A step clearing the whole block is counted against its target row.
Otherwise encode the common prefix followed by a single one marking
the first mismatch, padding the rest with zeros. That code cannot be
used by a later pair. The construction needs no assumption on how
many different patterns occur in a block.
-/

@[expose] public section

namespace QatlibQuantumCircuits.GreedyCnot22

open BinaryCircuit Finset

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) (ZMod 2)
variable {A B : Matrix (Fin n) (Fin n) (ZMod 2)} {q p : Fin n}
  {g f : Cnot (Fin n)} {b w : ℕ}

/-- A block starting at zero-based position b with width w. -/
def InBlock (b w : ℕ) (q : Fin n) : Prop := b ≤ q.val ∧ q.val < b + w

instance (b w : ℕ) (q : Fin n) : Decidable (InBlock b w q) :=
  inferInstanceAs (Decidable (b ≤ q.val ∧ q.val < b + w))

/-- There are at most n−b possible row indices and 2^w binary prefix codes. -/
abbrev Charge (n b w : ℕ) := Fin (n - b) ⊕ (Fin w → ZMod 2)

/-- Read a bit of the prefix code at a global column, padding outside by zero. -/
def readCode (b : ℕ) (code : Fin w → ZMod 2) (c : ℕ) : ZMod 2 :=
  if h : b ≤ c ∧ c < b + w then code ⟨c - b, by omega⟩ else 0

private def mark (A : Mat) (g : Cnot (Fin n)) (d : Fin n) (b w : ℕ) :
    Fin w → ZMod 2 := fun r =>
  if h : b + r.val < d.val then A g.control ⟨b + r.val, by omega⟩
  else if b + r.val = d.val then 1 else 0

private theorem read_mark {d : Fin n} (hc : Fin n) (inBlock : InBlock b w hc) :
    readCode b (mark A g d b w) hc.val =
      if hc < d then A g.control hc else if hc = d then 1 else 0 := by
  obtain ⟨lo, hi⟩ := inBlock
  simp [readCode, lo, hi, mark, Nat.add_sub_of_le lo, Fin.ext_iff]

/-- The two ways to account for a pivot operation within a block. -/
def Pays (b w : ℕ) (A : Mat) (g : Cnot (Fin n)) (x : Charge n b w) : Prop :=
  match x with
  | .inl z => b + z.val = g.target.val ∧
      ∀ c : Fin n, c.val < b + w → A g.control c = A g.target c
  | .inr code => ∃ d : Fin n, A g.control d ≠ A g.target d ∧
      readCode b code d.val = 1 ∧
      (∀ k : ℕ, d.val < k → readCode b code k = 0) ∧
      ∀ c < d, readCode b code c.val = A g.control c ∧
        readCode b code c.val = A g.target c

/-- Every step whose pivot belongs to this block has at least one charge. -/
theorem Step.has_charge (h : Step A q g) (win : InBlock b w q) :
    ∃ x : Charge n b w, Pays b w A g x := by
  obtain ⟨lo, hi⟩ := win
  let diff := univ.filter fun j : Fin n => j.val < b + w ∧ A g.control j ≠ A g.target j
  by_cases some : diff.Nonempty
  · let d := diff.min' some
    obtain ⟨dw, ne⟩ := (mem_filter.mp (diff.min'_mem some)).2
    have qd : q < d := lt_of_not_ge fun le => ne (h.common _ le)
    have ind : InBlock b w d := ⟨by omega, dw⟩
    refine ⟨.inr (mark A g d b w), d, ne, ?_, ?_, ?_⟩
    · rw [read_mark _ ind]
      simp
    · intro k hk
      unfold readCode
      split
      · rename_i hh
        have hbk : b + (k - b) = k := Nat.add_sub_of_le hh.1
        simp [mark, hbk, hk.ne.symm, not_lt_of_ge hk.le]
      · rfl
    · intro c cd
      have e : A g.control c = A g.target c := by
        by_contra cn
        exact (not_le_of_gt cd) (diff.min'_le c (mem_filter.mpr
          ⟨mem_univ _, lt_trans cd dw, cn⟩))
      suffices key : readCode b (mark A g d b w) c.val = A g.control c from
        ⟨key, key.trans e⟩
      by_cases low : b ≤ c.val
      · rw [read_mark _ (show InBlock b w c from ⟨low, lt_trans cd dw⟩), ite_eq_left cd]
      · have cq : c < q := by omega
        rw [h.first.before c cq _ (cq.trans_le h.pivot.2.2.1)]
        simp [readCode, low]
  · have ge := h.pivot.2.2.2
    have htb : b ≤ g.target.val := by omega
    refine ⟨.inl ⟨g.target.val - b, by omega⟩, Nat.add_sub_of_le htb, ?_⟩
    intro c hc
    exact of_not_not fun ne => some ⟨c, mem_filter.mpr ⟨mem_univ _, hc, ne⟩⟩

/-- No later step in the same block can reuse either kind of charge. -/
theorem Step.charge_exclusive (h : Step A q g) {x : Charge n b w} (paid : Pays b w A g x)
    (later : Later (g.parity * A) B) (step : Step B p f) (win : InBlock b w p) :
    ¬ Pays b w B f x := by
  intro other
  cases x with
  | inl z =>
    obtain ⟨e, eq⟩ := paid
    obtain ⟨e', _⟩ := other
    have et : f.target = g.target := Fin.ext (e'.symm.trans e)
    have cleared : ∀ c : Fin n, c.val < b + w → (g.parity * A) g.target c = 0 :=
      fun c hc => (greedy_step A h.ordered h.lower.upper h.lower.diag).2.2 c (eq c hc)
    have hz := later.zero_prefix cleared p win.2
    rw [← et, step.pivot.2.1] at hz
    exact one_ne_zero hz
  | inr code =>
    obtain ⟨d, diff, one, above, same⟩ := paid
    obtain ⟨e, _, one', above', same'⟩ := other
    have de : d = e := by
      rcases lt_trichotomy d e with lt | eq | gt
      · exact (one_ne_zero (one'.symm.trans (above _ lt))).elim
      · exact eq
      · exact (one_ne_zero (one.symm.trans (above' _ gt))).elim
    subst e
    have qd : q < d := lt_of_not_ge fun le => diff (h.common _ le)
    have control : f.control = g.control := h.prefix_unique qd diff later
      (fun c hc => (same' c hc).1.symm.trans (same c hc).1)
    have target : f.target = g.control := h.prefix_unique qd diff later
      (fun c hc => (same' c hc).2.symm.trans (same c hc).1)
    exact f.distinct (control.trans target.symm)

end QatlibQuantumCircuits.GreedyCnot22
