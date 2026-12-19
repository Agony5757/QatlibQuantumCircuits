module

public import QatlibQuantumCircuits.Papers.DepthOpt12.ExactColumns
public import QatlibQuantumCircuits.Papers.DepthOpt12.WireTraces

/-!
# Gate tallies and diagram certificates

A pair of schedules lists the same occurrences with the same order along
each wire. The first bounds ordinary depth. The second counts the non-Clifford
layers. The gate vector is invariant under the rescheduling.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DepthOpt12.Hardware

/-- Counts of H, P±, CNOT and T± in that order. -/
structure Bill where
  had : ℕ
  phase : ℕ
  cnot : ℕ
  t : ℕ
  deriving DecidableEq

def Bill.plus (x y : Bill) : Bill :=
  ⟨x.had+y.had,x.phase+y.phase,x.cnot+y.cnot,x.t+y.t⟩

def emptyBill : Bill := ⟨0,0,0,0⟩

theorem Bill.assoc (x y z : Bill) : (x.plus y).plus z = x.plus (y.plus z) := by
  simp [plus,Nat.add_assoc]

theorem Bill.comm (x y : Bill) : x.plus y = y.plus x := by simp [plus,Nat.add_comm]

variable {W : Type*}

def price (g : Instr W) : Bill := match g.2 with
  | .h => ⟨1,0,0,0⟩
  | .p | .pd => ⟨0,1,0,0⟩
  | .cx _ => ⟨0,0,1,0⟩
  | .t | .td => ⟨0,0,0,1⟩

def bill : List (Instr W) → Bill
  | [] => emptyBill
  | g::w => (price g).plus (bill w)

theorem bill_append (w v : List (Instr W)) : bill (w++v) = (bill w).plus (bill v) := by
  induction w with
  | nil => simp [bill,emptyBill,Bill.plus]
  | cons g w ih => rw [List.cons_append,bill,bill,ih,Bill.assoc]

theorem bill_perm {w v : List (Instr W)} (h : w.Perm v) : bill w = bill v := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [bill,bill,ih]
  | swap a b w => simp only [bill,← Bill.assoc]; rw [(price b).comm (price a)]
  | trans _ _ h g => exact h.trans g

/-- Ordered lists of nonempty layers, in matrix order. -/
abbrev Layers (W : Type*) := List (List (Instr W))

/-- The ordinary and T-depth schedules for a single diagram. -/
structure Diagram (n : ℕ) where
  ordinary : Layers (Fin n)
  phases : Layers (Fin n)

namespace Diagram

variable {n : ℕ}

def word (D : Diagram n) : List (Instr (Fin n)) := D.ordinary.flatten

def legalLayer (u : List (Instr (Fin n))) : Bool :=
  !u.isEmpty && decide (u.Pairwise fun a b => Disjoint (footprint a) (footprint b))

private theorem legalLayer_iff (u : List (Instr (Fin n))) :
    legalLayer u = true ↔ (device (Fin n)).Layer u := by
  simp [legalLayer,Device.Layer]
  intro _; rfl

/-- Check the supports, ordering, ordinary and T stage counts and all four
gate charges by finite reduction. -/
def test (D : Diagram n) (d t : ℕ) (v : Bill) : Bool :=
  D.ordinary.all legalLayer && D.phases.all legalLayer &&
    (List.finRange n).all (fun i => decide (traceWire i D.word = traceWire i D.phases.flatten)) &&
    decide (D.ordinary.length = d) && decide (tdepth D.phases = t) && decide (bill D.word = v)

/-- The two schedules are linked to one exact quantum operator. -/
structure Verified (D : Diagram n) (d t : ℕ) (v : Bill) : Prop where
  ordinaryLegal : Legal D.ordinary
  phaseLegal : Legal D.phases
  traces : SameTraces D.word D.phases.flatten
  ordinaryDepth : D.ordinary.length = d
  phaseDepth : tdepth D.phases = t
  cost : bill D.word = v

theorem verify {D : Diagram n} {d t : ℕ} {v : Bill} (h : test D d t v) : D.Verified d t v := by
  simp only [test,Bool.and_eq_true,List.all_eq_true,legalLayer_iff,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨ho,hp⟩,he⟩,hd⟩,ht⟩,hv⟩ := h
  exact ⟨ho,hp,fun i => he i (List.mem_finRange i),hd,ht,hv⟩

theorem Verified.action {D : Diagram n} {d t : ℕ} {v : Bill} (h : D.Verified d t v) :
    value D.phases.flatten = value D.word := h.traces.correct.2.symm

theorem Verified.cost_both {D : Diagram n} {d t : ℕ} {v : Bill} (h : D.Verified d t v) :
    bill D.phases.flatten = v := (bill_perm h.traces.correct.1).symm.trans h.cost

theorem Verified.critical {D : Diagram n} {d t : ℕ} {v : Bill} (h : D.Verified d t v) :
    (device (Fin n)).Depth D.word d := by
  rw [← h.ordinaryDepth]
  exact (device _).flatten_depth _ h.ordinaryLegal

end Diagram
end QatlibQuantumCircuits.DepthOpt12.Hardware
