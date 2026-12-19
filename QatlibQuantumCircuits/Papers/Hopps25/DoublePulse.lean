module

public import QatlibQuantumCircuits.Papers.Hopps25.Disjunction
public import QatlibQuantumCircuits.Papers.Hopps25.Serial
public import QatlibQuantumCircuits.Papers.Hopps25.Presence

/-!
# Two identical CNOT occurrences in a primary optimum

For the required sum and final identity, a compute/uncompute pair is
unavoidable. The edge flag records only presence in a given layer.
-/

@[expose] public section

namespace QatlibQuantumCircuits.Hopps25.Control

open BinaryCircuit CnotHoles23 Matrix Level

def pulse : Job Q Unit := ⟨⊤,1,1,[((),sum)]⟩

theorem xor_row : a.parity 1 = sum := by
  have ha : a.parity = updateRow (1 : Mat Q) 1 ((1 : Mat Q) 1 + (1 : Mat Q) 0) :=
    (mul_one a.parity).symm.trans (a.parity_mul _)
  rw [ha,updateRow_self]
  funext j
  revert j
  decide +kernel

theorem compute_uncompute : pulse.Accepts [a,a] := by
  refine ⟨fun g _ => g.distinct,?_,?_⟩
  · change circuitParity ([a] ++ [a]) * (1 : Mat Q) = 1
    rw [circuitParity_append,show circuitParity [a] = a.parity by simp [circuitParity],a.parity_sq,
      mul_one]
  · intro p hp
    obtain rfl : p = ((),sum) := by simpa [pulse] using hp
    exact ⟨[a],[a],1,rfl,by simpa [circuitParity,pulse] using xor_row⟩

theorem depth_lower {s : Bool} {ls : Layers Q} (h : Solution pulse s ls) : 2 ≤ ls.length := by
  have hv : Visits 1 ls.flatten sum := h.2.2.2 ((),sum) List.mem_cons_self
  match ls with
  | [] => exact False.elim (absent ((visits_nil ..).mp hv))
  | [gs] =>
    have hc := (h.1 gs List.mem_cons_self).1.2.1
    have hf : circuitParity gs * (1 : Mat Q) = 1 := by simpa [pulse] using h.2.2.1
    have hv' := (hc.visits 1 sum).mp (by simpa using hv)
    rw [hf] at hv'
    exact False.elim (absent (hv'.elim id id))
  | _ :: _ :: _ => simp

theorem count_lower {gs : List (Cnot Q)} (h : pulse.Accepts gs) : 2 ≤ gs.length :=
  by simpa using depth_lower (h.serialize true)

def zeroLayer : Fin 2 → Fin 2 := fun _ => 0
def twice : Fin 2 → Cnot Q := fun _ => a

theorem same_flag :
    Unique (oneHot zeroLayer) ∧ Next (oneHot zeroLayer) ∧ Ordered (oneHot zeroLayer) ∧
    Printed (oneHot zeroLayer) ∧ Presence zeroLayer twice (flags zeroLayer twice) ∧
    (∀ l, Matching (flags zeroLayer twice l)) ∧ Bound (oneHot zeroLayer) 1 ∧
    ¬ Separate zeroLayer twice := by
  have h : Monotone zeroLayer := fun _ _ _ => le_rfl
  have hp := present zeroLayer twice
  refine ⟨?_,monotone_next h,(ordered_iff _).mpr h,(printed_iff _).mpr (fun _ _ _ => Or.inl rfl),
    hp,hp.match_iff.mpr (fun _ _ _ => Or.inl rfl),(bound_iff _ _).mpr (fun _ => by change (0 : ℕ) < 1; decide),?_⟩
  · intro k
    simp [oneHot]
  · exact fun hs => hs 0 1 (by decide) rfl 0 (Or.inl rfl) (Or.inl rfl)

/-- The defect survives fixing the parity-update clauses and the ordering rule. -/
theorem false_depth :
    Model pulse true (write 1 (singles (List.ofFn twice))) ∧
    (∀ gs, pulse.Accepts gs → (List.ofFn twice).length ≤ gs.length) ∧
    (∀ l, Matching (flags zeroLayer twice l)) ∧ Bound (oneHot zeroLayer) 1 ∧
    ¬ ∃ ls, Solution pulse false ls ∧ ls.length ≤ 1 := by
  refine ⟨(compute_uncompute.serialize true).encode.1,fun gs hg => ?_,
    same_flag.2.2.2.2.2.1,same_flag.2.2.2.2.2.2.1,?_⟩
  · rw [List.length_ofFn]
    exact count_lower hg
  · rintro ⟨ls,h,hh⟩
    exact (show ¬ (2 : ℕ) ≤ 1 by decide) ((depth_lower h).trans hh)

end QatlibQuantumCircuits.Hopps25.Control
