module

public import QatlibQuantumCircuits.Papers.Hopps25.PhaseExtraction
public import QatlibQuantumCircuits.Papers.CnotHoles23.PortAction

/-!
# Occurrences and parameters in a phase table

The index is a rotation occurrence. Equal rows and equal parameter
values remain distinct until an explicit combination of terms.
-/

@[expose] public section

namespace QatlibQuantumCircuits.Hopps25

open BinaryCircuit CnotHoles23 Matrix

abbrev Mat (V : Type*) := Matrix V V F
abbrev Record (V H : Type*) := H × Bits V

variable {V H : Type*}

def instantiate (θ : H → ℝ) : Word V H → List (Gate V) :=
  List.map fun
  | .cx g => .cnot g
  | .hole i h => .phase i (θ h)

def weight (θ : H → ℝ) (r : Record V H) : PhaseTerm V := (r.2,θ r.1)

def table (T : H → Bits V) (hs : List H) : List (Record V H) :=
  hs.map fun h => (h,T h)

variable [Fintype V] [DecidableEq V]

def records : Word V H → Mat V → List (Record V H)
  | [], _ => []
  | .cx g :: w, A => records w (g.parity * A)
  | .hole i h :: w, A => (h,A i) :: records w A

@[simp] theorem record_names (w : Word V H) (A : Mat V) :
    (records w A).map Prod.fst = names w := by
  induction w generalizing A with
  | nil => rfl
  | cons a w ih => cases a <;> simp [records,ih,names,cuts]

theorem record_append (w u : Word V H) (A : Mat V) :
    records (w ++ u) A = records w A ++ records u (circuitParity (cnotList w) * A) := by
  induction w generalizing A with
  | nil => simp [records,cnotList,circuitParity]
  | cons a w ih =>
    cases a with
    | hole i h => simp [records,ih,cnotList]
    | cx g =>
      rw [List.cons_append,records,ih,records]
      change _ = _ ++ records u (circuitParity ([g] ++ cnotList w) * A)
      rw [circuitParity_append,mul_assoc,show circuitParity [g] = g.parity by simp [circuitParity]]

/-- The labelled table specializes to the original extractor for every choice of angles. -/
theorem instantiate_extract (w : Word V H) (θ : H → ℝ) (A : Mat V) :
    extract (instantiate θ w) A =
      (circuitParity (cnotList w) * A, (records w A).map (weight θ)) := by
  induction w generalizing A with
  | nil => simp [instantiate,extract,records,cnotList,circuitParity]
  | cons a w ih =>
    cases a with
    | hole i h =>
      change extract (.phase i (θ h) :: instantiate θ w) A = _
      rw [extract,ih]
      rfl
    | cx g =>
      change extract (.cnot g :: instantiate θ w) A =
        (circuitParity ([g] ++ cnotList w) * A,_)
      rw [extract,← Cnot.parity_mul,ih,circuitParity_append,mul_assoc]
      rw [show circuitParity [g] = g.parity by simp [circuitParity]]
      rfl

omit [DecidableEq V] in
theorem weighted_sum {r s : List (Record V H)} (h : r.Perm s) (θ : H → ℝ) (x : Bits V) :
    evalTerms (r.map (weight θ)) x = evalTerms (s.map (weight θ)) x :=
  ((h.map _).map _).sum_eq

/-- Arbitrarily many independent rotations can refer to a single row. -/
theorem repeat_row (i : V) (hs : List H) (A : Mat V) :
    records (hs.map fun h => .hole i h) A = table (fun _ => A i) hs := by
  induction hs with
  | nil => rfl
  | cons h hs ih => simp [records,ih,table]

omit [Fintype V] in
theorem repeated_angles (i : V) (a b : ℝ) (hne : a ≠ b) :
    ∃ r : Bits V, (r,a) ∈ (extract [.phase i a,.phase i b] (1 : Mat V)).2 ∧
      (r,b) ∈ (extract [.phase i a,.phase i b] (1 : Mat V)).2 ∧ a ≠ b := by
  exact ⟨(1 : Mat V) i, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self, hne⟩

end QatlibQuantumCircuits.Hopps25
