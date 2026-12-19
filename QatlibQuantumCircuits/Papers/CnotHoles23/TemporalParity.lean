module

public import QatlibQuantumCircuits.Papers.CnotHoles23.Temporal

/-!
# Global parity substitution across holes

The terminal numbering records both the outgoing logical wires and the
predecessor of every cut. Two temporal circuits may have entirely different
block decompositions, including different orders of independent holes.
-/

@[expose] public section

namespace QatlibQuantumCircuits.CnotHoles23

open BinaryCircuit Matrix

variable {V H : Type*} [DecidableEq V] [DecidableEq H] [Fintype V] [Fintype H]

/-- Reading the output ports and propagating backwards evaluates precisely
the reverse temporal CNOT word. -/
theorem back_temporal (w : Word V H) (e : Frame V H) (z : Bits (V ⊕ H)) :
    back w (readPorts (finish e w) z) =
    readPorts e (circuitParity (temporal e w).reverse *ᵥ z) := by
  induction w generalizing e with
  | nil => simp [finish,temporal,circuitParity]
  | cons a w ih =>
    cases a with
    | cx g =>
      rw [finish,back_cons,ih,temporal,List.reverse_cons,circuitParity_append]
      have he : circuitParity [address e g] = (address e g).parity := by simp [circuitParity]
      rw [he,← mulVec_mulVec,Cnot.parity_mulVec]
      exact (read_toggle e g _).symm
    | hole i h =>
      rw [finish,back_cons,ih,temporal,read_advance,move,exchange_twice i h]

theorem reverse_eq {u v : List (Cnot V)} (h : circuitParity u = circuitParity v) :
    circuitParity u.reverse = circuitParity v.reverse := by
  have e := circuitParity_rev_mul v.reverse
  rw [List.reverse_reverse,← h] at e
  calc
    _ = circuitParity u.reverse * (circuitParity u * circuitParity v.reverse) := by
      rw [e,mul_one]
    _ = _ := by rw [← mul_assoc,circuitParity_rev_mul,one_mul]

/-- The two normal forms, using either named temporal wires or paired
inputs and outputs, express the same equality. -/
theorem temporal_iff {u v : Word V H} {e : Frame V H} (hf : finish e u = finish e v) :
    circuitParity (temporal e u) = circuitParity (temporal e v) ↔ back u = back v := by
  constructor
  · intro h
    funext z
    obtain ⟨y,rfl⟩ : ∃ y, readPorts (finish e u) y = z := ⟨_,read_place _ _⟩
    rw [back_temporal,hf,back_temporal,reverse_eq h]
  · intro h
    have he : circuitParity (temporal e u).reverse = circuitParity (temporal e v).reverse := by
      apply Matrix.mulVec_injective
      funext z
      apply read_injective e
      rw [← back_temporal,← back_temporal,h,hf]
    simpa only [List.reverse_reverse] using reverse_eq he

/-- The comb equality used by global synthesis. The input and output
numbering and named sites agree. No equality of slices is required. -/
theorem replace_temporal {u v : Word V H} {e : Frame V H}
    (hu : Once u) (hv : Once v) (hn : ∀ h, h ∈ names u ↔ h ∈ names v)
    (hf : finish e u = finish e v)
    (hp : circuitParity (temporal e u) = circuitParity (temporal e v)) (p : H → Local) :
    play p u = play p v := replace_open hu hv hn ((temporal_iff hf).mp hp) p

end QatlibQuantumCircuits.CnotHoles23
