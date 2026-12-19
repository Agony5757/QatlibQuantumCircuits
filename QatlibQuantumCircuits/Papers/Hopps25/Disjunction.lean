module

public import QatlibQuantumCircuits.Papers.Hopps25.Control

/-!
# The outer connectives and the interpretation of a horizon
-/

@[expose] public section

namespace QatlibQuantumCircuits.Hopps25.Control

open BinaryCircuit CnotHoles23 Matrix

/-- On two wires the sum row is not present at the input. -/
theorem absent : ¬ ∃ i : Q, (1 : Mat Q) i = sum := by
  rintro ⟨i,hi⟩
  have h : ∀ j : Q, (1 : Mat Q) j (1-j) ≠ sum (1-j) := by decide +kernel
  exact h i (congrFun hi _)

/-- A single matching coefficient does not certify an endpoint. -/
theorem some_bit : (∃ i j, wrong i j = (1 : Mat Q) i j) ∧ wrong ≠ 1 :=
  ⟨⟨1,1,by decide⟩,fun he => modified 0 (congrArg (fun M : Mat Q => M 0) he)⟩

def pair : List (Record Q Unit) := [((),(1 : Mat Q) 0),((),sum)]

theorem some_term :
    (∃ p ∈ pair, Seen 1 [] p.2) ∧ ¬ ∀ p ∈ pair, Seen 1 [] p.2 := by
  refine ⟨⟨_,List.mem_cons_self,seen_start 1 [] 0⟩,fun h => ?_⟩
  have e : Seen 1 [] sum := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
  exact absent (by simpa [Seen] using e)


def line3 : Cnot (Fin 3) := ⟨0,1,by decide⟩
def other : Bits (Fin 3) := fun _ => 1

/-- A positive horizon with a single legal gate and a missing nonzero term. -/
theorem missed_input :
    let t := (encodeLayer [line3],line3.parity)
    let s : Bits (Fin 3) := (1 : Mat (Fin 3)) 0
    let rs : List (Record (Fin 3) Unit) := [((),s),((),other)]
    Valid (⊤ : SimpleGraph (Fin 3)) true line3.parity 1 [t] ∧
    (∃ p ∈ rs, Seen 1 [t] p.2) ∧ ¬ ∀ p ∈ rs, Seen 1 [t] p.2 := by
  have hr : Represents (encodeLayer [line3]) [line3] := Clean.represents (gs := [line3]) (by simp [Clean])
  have hc : Clean [line3] := by simp [Clean]
  have ht : Transition (encodeLayer [line3]) 1 line3.parity :=
    (hr.transition hc).mpr (by simp [circuitParity])
  dsimp only
  refine ⟨⟨(hr.domain _).mpr (fun g _ => g.distinct),(hr.cards _).mpr ⟨by simp,hc,fun _ => rfl⟩,ht,rfl⟩,
    ⟨_,List.mem_cons_self,seen_start _ _ 0⟩,fun h => ?_⟩
  have hp : Seen 1 [(encodeLayer [line3],line3.parity)] other := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
  rw [seen_cons] at hp
  rcases hp with e|e
  · obtain ⟨i,hi⟩ := e
    exact (show ∀ j : Fin 3, (1 : Mat (Fin 3)) j (j+1) ≠ other (j+1) by decide +kernel) i (congrFun hi _)
  · simp only [Seen,List.map_nil,List.mem_singleton,exists_eq_left] at e
    obtain ⟨i,hi⟩ := e
    have ha : line3.parity = updateRow (1 : Mat (Fin 3)) 1 ((1 : Mat (Fin 3)) 1 + (1 : Mat (Fin 3)) 0) :=
      (mul_one line3.parity).symm.trans (line3.parity_mul _)
    rw [ha] at hi
    by_cases he : i = 1
    · subst i
      exact (show ((1 : Mat (Fin 3)) 1 + (1 : Mat (Fin 3)) 0) 2 ≠ other 2 by decide)
        (by simpa using congrFun hi 2)
    · rw [updateRow_ne he] at hi
      exact (show ∀ j : Fin 3, (1 : Mat (Fin 3)) j (j+1) ≠ other (j+1) by decide +kernel)
        i (congrFun hi _)

end QatlibQuantumCircuits.Hopps25.Control
