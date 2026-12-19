module

public import QatlibQuantumCircuits.Papers.Hopps25.Transition
public import QatlibQuantumCircuits.Papers.Hopps25.Placement

/-!
# A finite horizon of Boolean edge and parity variables

One cell contains the active directed edges at k and the parity bits
at k+1. The initial matrix is supplied separately. The formulas use
conjunction over all indices, explicit existential row matching and
the strengthened frame condition.
-/

@[expose] public section

namespace QatlibQuantumCircuits.Hopps25

open BinaryCircuit CnotHoles23 Matrix

abbrev Cell (V : Type*) := Mask V × Mat V
abbrev Assignment (V : Type*) := List (Cell V)
abbrev Layers (V : Type*) := List (List (Cnot V))

variable {V H : Type*}

def Valid (G : SimpleGraph V) (s : Bool) (B : Mat V) :
    Mat V → Assignment V → Prop
  | A, [] => A = B
  | A, (b,M)::ts =>
    Supported G b ∧ Cards s b ∧ Transition b A M ∧ Valid G s B M ts

def Seen (A : Mat V) (ts : Assignment V) (r : Bits V) : Prop :=
  ∃ M ∈ A :: ts.map Prod.snd, ∃ i, M i = r

def Model (J : Job V H) (s : Bool) (ts : Assignment V) : Prop :=
  Valid J.graph s J.goal J.start ts ∧ ∀ p ∈ J.terms, Seen J.start ts p.2

def Legal (G : SimpleGraph V) (s : Bool) (ls : Layers V) : Prop :=
  ∀ gs ∈ ls, LayerOK s gs ∧ ∀ g ∈ gs, G.Adj g.control g.target

def Mirrors (ts : Assignment V) (ls : Layers V) : Prop :=
  List.Forall₂ (fun t => Represents t.1) ts ls

theorem seen_cons (A : Mat V) (t : Cell V) (ts : Assignment V) (r : Bits V) :
    Seen A (t :: ts) r ↔ (∃ i, A i = r) ∨ Seen t.2 ts r := by
  simp [Seen]

theorem seen_start (A : Mat V) (ts : Assignment V) (i : V) : Seen A ts (A i) :=
  ⟨A,List.mem_cons_self,i,rfl⟩

theorem legal_cons (G : SimpleGraph V) (s : Bool) (gs : List (Cnot V)) (ls : Layers V) :
    Legal G s (gs::ls) ↔
      (LayerOK s gs ∧ ∀ g ∈ gs, G.Adj g.control g.target) ∧ Legal G s ls := by
  simp [Legal]

variable [Fintype V]

/-- The index set for (22) is the set of the actual cells. -/
def population (b : Mask V) : ℕ := (Finset.univ.filter (fun e => b e = true)).card

def count (ts : Assignment V) : ℕ := (ts.map fun c => population c.1).sum

theorem Represents.population_eq {b : Mask V} {gs : List (Cnot V)} (h : Represents b gs) :
    population b = gs.length := by
  classical
  have e : (Finset.univ.filter (fun e => b e = true)) = (gs.map ends).toFinset := by
    ext i
    simp [h.2]
  rw [population,e,List.toFinset_card_of_nodup h.1,List.length_map]

theorem Mirrors.cost {ts : Assignment V} {ls : Layers V} (h : Mirrors ts ls) :
    ts.length = ls.length ∧ count ts = ls.flatten.length := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | cons h _ ih =>
    constructor
    · simp only [List.length_cons,ih.1]
    · rw [count,List.map_cons,List.sum_cons,List.flatten_cons,List.length_append,h.population_eq]
      exact congrArg (_ + ·) ih.2

variable [DecidableEq V]

def Solution (J : Job V H) (s : Bool) (ls : Layers V) : Prop :=
  Legal J.graph s ls ∧ J.Accepts ls.flatten

theorem boundary_step {gs : List (Cnot V)} (hc : Clean gs) (A : Mat V)
    (t : Cell V) (ht : t.2 = circuitParity gs * A) (ts : Assignment V) (ls : Layers V)
    (ih : ∀ r, Seen t.2 ts r ↔ Visits t.2 ls.flatten r) (r : Bits V) :
    Seen A (t::ts) r ↔ Visits A (gs::ls).flatten r := by
  rw [seen_cons,List.flatten_cons,visits_append,hc.visits,← ht,← ih]
  exact ⟨fun h => h.imp_left Or.inl,by
    rintro ((ha|⟨i,rfl⟩)|h)
    · exact Or.inl ha
    · exact Or.inr (seen_start _ _ _)
    · exact Or.inr h⟩

end QatlibQuantumCircuits.Hopps25
