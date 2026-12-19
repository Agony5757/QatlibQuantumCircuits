module

public import QatlibQuantumCircuits.Papers.Hopps25.Occurrences

/-!
# The rows visited by a CNOT word

Both end boundaries count. A visit depends only on the binary word and
is independent of how many rotations are inserted at the same boundary.
-/

@[expose] public section

namespace QatlibQuantumCircuits.Hopps25

open BinaryCircuit CnotHoles23 Matrix

variable {V H : Type*} [Fintype V] [DecidableEq V]

def Visits (A : Mat V) (gs : List (Cnot V)) (r : Bits V) : Prop :=
  ∃ l t i, gs = l ++ t ∧ (circuitParity l * A) i = r

theorem visits_append (A : Mat V) (gs us : List (Cnot V)) (r : Bits V) :
    Visits A (gs ++ us) r ↔ Visits A gs r ∨ Visits (circuitParity gs * A) us r := by
  constructor
  · rintro ⟨l,t,i,e,hr⟩
    rcases List.append_eq_append_iff.mp e with ⟨u,hl,hs⟩|⟨u,hg,ht⟩
    · subst l
      rw [circuitParity_append,mul_assoc] at hr
      exact Or.inr ⟨u,t,i,hs,hr⟩
    · exact Or.inl ⟨l,u,i,hg,hr⟩
  · rintro (⟨l,t,i,rfl,hr⟩|⟨l,t,i,rfl,hr⟩)
    · exact ⟨l,t++us,i,List.append_assoc ..,hr⟩
    · exact ⟨gs++l,t,i,(List.append_assoc ..).symm,by rwa [circuitParity_append,mul_assoc]⟩

theorem visits_first (A : Mat V) (gs : List (Cnot V)) (i : V) : Visits A gs (A i) :=
  ⟨[],gs,i,rfl,by simp [circuitParity]⟩

theorem visits_last (A : Mat V) (gs : List (Cnot V)) (i : V) :
    Visits A gs ((circuitParity gs * A) i) :=
  ⟨gs,[],i,by simp,rfl⟩

@[simp] theorem visits_nil (A : Mat V) (r : Bits V) :
    Visits A [] r ↔ ∃ i, A i = r := by simp [Visits,circuitParity, List.append_eq_nil_iff]

theorem visits_cons (A : Mat V) (g : Cnot V) (gs : List (Cnot V)) (r : Bits V) :
    Visits A (g::gs) r ↔ (∃ i, A i = r) ∨ Visits (g.parity * A) gs r := by
  constructor
  · rintro ⟨l,t,i,e,hr⟩
    cases l with
    | nil => exact Or.inl ⟨i,by simpa [circuitParity] using hr⟩
    | cons a l =>
      obtain ⟨rfl,hs⟩ := List.cons.inj e
      change (circuitParity ([g] ++ l) * A) i = r at hr
      rw [circuitParity_append,mul_assoc,show circuitParity [g] = g.parity by simp [circuitParity]] at hr
      exact Or.inr ⟨l,t,i,hs,hr⟩
  · rintro (⟨i,rfl⟩|h)
    · exact visits_first A _ i
    · exact (visits_append A [g] gs r).mpr (Or.inr (by simpa [circuitParity] using h))

theorem recorded_visit {w : Word V H} {A : Mat V} {h : H} {r : Bits V}
    (hr : (h,r) ∈ records w A) : Visits A (cnotList w) r := by
  induction w generalizing A with
  | nil => contradiction
  | cons a w ih =>
    cases a with
    | cx g => exact (visits_cons A g _ r).mpr (Or.inr (ih hr))
    | hole i k =>
      rw [records,List.mem_cons] at hr
      rcases hr with eq|hr
      · rw [(Prod.mk.inj eq).2]
        exact visits_first _ _ _
      · exact ih hr

end QatlibQuantumCircuits.Hopps25
