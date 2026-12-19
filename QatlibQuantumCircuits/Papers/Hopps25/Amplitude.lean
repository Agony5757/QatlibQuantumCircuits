module

public import QatlibQuantumCircuits.Papers.Hopps25.Turns

/-!
# Exact phase action on arbitrary amplitudes
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.Hopps25

open BinaryCircuit CnotHoles23 Matrix
open Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CircuitLang.QueryWords

variable {V H : Type*} [Fintype V] [DecidableEq V]

def phaseSum (δ θ : H → ℝ) (rs : List (Record V H)) (x : Bits V) : ℝ :=
  (rs.map fun r => δ r.1).sum + evalTerms (rs.map (weight θ)) x

omit [DecidableEq V] in
theorem phase_perm (δ θ : H → ℝ) {r s : List (Record V H)} (h : r.Perm s) (x : Bits V) :
    phaseSum δ θ r x = phaseSum δ θ s x :=
  congrArg₂ (· + ·) (h.map (fun r => δ r.1)).sum_eq (weighted_sum h θ x)

theorem phase_play (w : Word V H) (δ θ : H → ℝ) (A : Mat V) (ψ : Amplitudes V) (x : Bits V) :
    play (fun h => rotate (δ h) (θ h)) w ψ ((circuitParity (cnotList w) * A) *ᵥ x) =
      cis (phaseSum δ θ (records w A) x) * ψ (A *ᵥ x) := by
  induction w generalizing A ψ with
  | nil => simp [cnotList,circuitParity,records,phaseSum,evalTerms,play]
  | cons a w ih =>
    cases a with
    | cx g =>
      change play _ w (ψ ∘ toggle g) ((circuitParity ([g] ++ cnotList w) * A) *ᵥ x) = _
      rw [circuitParity_append,mul_assoc,show circuitParity [g] = g.parity by simp [circuitParity],
        ih,records,Function.comp_apply]
      rw [← mulVec_mulVec,show toggle g = g.parity.mulVec by funext y; exact (g.parity_mulVec y).symm,
        mulVec_mulVec,g.parity_sq,one_mulVec]
    | hole i h =>
      change play _ w (localAction i (rotate (δ h) (θ h)) ψ) ((circuitParity (cnotList w) * A) *ᵥ x) = _
      rw [ih,rotate_action,records,← mul_assoc,← cis_add]
      simp only [phaseSum,evalTerms,List.map_cons,List.sum_cons,weight,mulVec]
      congr 2
      abel

variable {n : ℕ}

/-- Each output label has an input witness, by reversing the actual CNOT word. -/
theorem output_onto (gs : List (Cnot V)) : Function.Surjective (circuitParity gs).mulVec := by
  intro y
  refine ⟨circuitParity gs.reverse *ᵥ y, ?_⟩
  rw [mulVec_mulVec,show circuitParity gs * circuitParity gs.reverse = 1 by
        simpa using circuitParity_rev_mul gs.reverse, one_mulVec]

theorem physical_phase (w : Word (Fin n) H) (δ θ : H → ℝ)
    (ψ : QState (Reg n)) (x : Bits (Fin n)) :
    Run 1 (physical (fun h => rotate (δ h) (θ h)) w) ψ
        (decode (circuitParity (cnotList w) *ᵥ x)) =
      cis (phaseSum δ θ (records w 1) x) * ψ (decode x) := by
  have h := physical_run (fun h => rotate (δ h) (θ h)) w (ψ ∘ decode)
  rw [show (ψ ∘ decode) ∘ encode = ψ by funext y; simp] at h
  have he := phase_play w δ θ 1 (ψ ∘ decode) x
  rw [mul_one,one_mulVec] at he
  rw [h,Function.comp_apply,encode_decode,he]
  rfl

theorem relative_amplitude (w : Word (Fin n) H) (θ : H → ℝ)
    (ψ : QState (Reg n)) (x : Bits (Fin n)) :
    Run 1 (physical (fun h => rotate 0 (θ h)) w) ψ
        (decode ((extract (instantiate θ w) 1).1 *ᵥ x)) =
      cis (evalTerms (extract (instantiate θ w) 1).2 x) * ψ (decode x) := by
  simpa [instantiate_extract,phaseSum] using physical_phase w (fun _ => 0) θ ψ x

theorem rz_amplitude (w : Word (Fin n) H) (θ : H → ℝ)
    (ψ : QState (Reg n)) (x : Bits (Fin n)) :
    Run 1 (physical (fun h => rz (θ h)) w) ψ
        (decode (circuitParity (cnotList w) *ᵥ x)) =
      cis (((names w).map fun h => -(θ h/2)).sum) *
        (cis (evalTerms (extract (instantiate θ w) 1).2 x) * ψ (decode x)) := by
  rw [← mul_assoc,← cis_add,instantiate_extract,← record_names w 1,List.map_map]
  exact physical_phase w (fun h => -(θ h/2)) θ ψ x

end QatlibQuantumCircuits.Hopps25
