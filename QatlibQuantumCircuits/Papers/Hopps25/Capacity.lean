module

public import QatlibQuantumCircuits.Papers.Hopps25.Serial

/-!
# Capacity of a simultaneous layer
-/

@[expose] public section

namespace QatlibQuantumCircuits.Hopps25

open BinaryCircuit

variable {V : Type*}

def wires (gs : List (Cnot V)) := gs.flatMap fun g => [g.control,g.target]

theorem wires_mem (i : V) (gs : List (Cnot V)) :
    i ∈ wires gs ↔ ∃ g ∈ gs, Hits i (ends g) := by simp [wires,Hits,ends]

theorem wires_length (gs : List (Cnot V)) : (wires gs).length = 2 * gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change (g.control :: g.target :: wires gs).length = _
    simp only [List.length_cons,ih]
    omega

theorem Clean.distinct_wires {gs : List (Cnot V)} (hc : Clean gs) : (wires gs).Nodup := by
  induction gs with
  | nil => exact .nil
  | cons g gs ih =>
    obtain ⟨ha,hc⟩ := List.pairwise_cons.mp hc
    change (g.control :: g.target :: wires gs).Nodup
    have h i (hi : Hits i (ends g)) : i ∉ wires gs := by
      intro he
      obtain ⟨a,hg,hj⟩ := (wires_mem ..).mp he
      exact ha a hg i hi hj
    exact List.nodup_cons.mpr ⟨by simp [g.distinct,h g.control (Or.inl rfl)],
      List.nodup_cons.mpr ⟨h g.target (Or.inr rfl),ih hc⟩⟩

variable [Fintype V]

theorem Clean.capacity {gs : List (Cnot V)} (hc : Clean gs) :
    gs.length ≤ Fintype.card V / 2 := by
  have h := hc.distinct_wires.length_le_card
  rw [wires_length] at h
  omega

theorem Legal.capacity {G : SimpleGraph V} {s : Bool} {ls : Layers V} (hl : Legal G s ls) :
    ls.flatten.length ≤ ls.length * (Fintype.card V / 2) := by
  induction ls with
  | nil => simp
  | cons gs ls ih =>
    obtain ⟨⟨ho,_⟩,ht⟩ := (legal_cons ..).mp hl
    rw [List.length_cons,List.flatten_cons,List.length_append,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih ht) ho.2.1.capacity

end QatlibQuantumCircuits.Hopps25
