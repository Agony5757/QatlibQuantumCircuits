module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.FinalRows
public import QatlibQuantumCircuits.Papers.ApproxDiag24.Exact
public import QatlibQuantumCircuits.Papers.ApproxDiag24.Required

/-!
# Sharp worst-case count in the ancilla-free CNOT and phase model

A diagonal flipping the sign of just the all-zero basis vector forces
every nonconstant parity to occur. The lower bound even permits arbitrary
one-wire diagonal phases and a free overall scalar.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ApproxDiag24

open BinaryCircuit CnotHoles23 Matrix
open Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Foundations.PureStateMath
open Hopps25 (program phaseSum records)

variable {n : ℕ} {H : Type*}

def realization (w : Word (Fin n) H) (δ θ : H → ℝ) (v : ℝ) :=
  Step.gate (scalar n v) :: program w δ θ

def Implements (f : Angles (Fin n)) (w : Word (Fin n) H) (δ θ : H → ℝ) (v : ℝ) :=
  ∀ ψ y, Run 1 (realization w δ θ v) ψ y = phase (f (encode y)) * ψ y

theorem realization_action (w : Word (Fin n) H) (δ θ : H → ℝ) (v : ℝ)
    (ψ : QState (Reg n)) (x : Mask (Fin n)) :
    Run 1 (realization w δ θ v) ψ (decode (circuitParity (cnotList w) *ᵥ x)) =
      phase (2*Real.pi*phaseSum δ θ (records w 1) x + v) * ψ (decode x) := by
  rw [realization,run_gate,program,Hopps25.physical_phase,cis_phase,phase_add,mul_assoc (phase _)]
  exact congrArg (_ * ·) (Matrix.mulVec_diagonal (fun _ => phase v) ψ (decode x))

theorem implementation_data {w : Word (Fin n) H} {δ θ : H → ℝ} {v : ℝ}
    {f : Angles (Fin n)} (h : Implements f w δ θ v) :
    circuitParity (cnotList w) = 1 ∧
    ∀ x, phase (2*Real.pi*phaseSum δ θ (records w 1) x + v) = phase (f x) := by
  have hx (x : Mask (Fin n)) : circuitParity (cnotList w) *ᵥ x = x := by
    by_contra hn
    let ψ : QState (Reg n) := fun y => if encode y = x then 1 else 0
    have he := realization_action w δ θ v ψ x
    rw [h ψ] at he
    simp [ψ,hn,phase] at he
    exact Complex.exp_ne_zero _ he.symm
  have hg : circuitParity (cnotList w) = 1 :=
    Matrix.mulVec_injective (by funext x; rw [hx,one_mulVec])
  refine ⟨hg,fun x => ?_⟩
  have he := realization_action w δ θ v (fun _ => 1) x
  rw [h,hx,encode_decode,mul_one,mul_one] at he
  exact he.symm

theorem necessary_full {w : Word (Fin n) H} {δ θ : H → ℝ} {v : ℝ}
    (h : Implements spike w δ θ v) : Ready Finset.univ (cnotList w) := by
  obtain ⟨hp,hf⟩ := implementation_data h
  refine ⟨hp,fun s _ hs => ?_⟩
  obtain ⟨a,ha⟩ := required hf s hs
  exact Hopps25.recorded_visit ha

theorem spike_lower {w : Word (Fin n) H} {δ θ : H → ℝ} {v : ℝ}
    (h : Implements spike w δ θ v) : 2^n - 2 ≤ (cnotList w).length :=
  by simpa using full_lower (necessary_full h)

theorem sharp (n : ℕ) : IsLeast {k | ∀ f : Angles (Fin n), ∃ w : Template n, ∃ δ θ v,
    Implements f w δ θ v ∧ (cnotList w).length ≤ k} (2^n-2) := by
  constructor
  · intro f
    obtain ⟨w,hc,_,ht⟩ := exact_synthesis n
    exact ⟨w,offset (coefficients f),angle (coefficients f),dc (coefficients f) Finset.univ,
      (ht f).2.2.2,hc.le⟩
  · intro k h
    obtain ⟨w,δ,θ,v,hw,hc⟩ := h spike
    exact (spike_lower hw).trans hc

end QatlibQuantumCircuits.ApproxDiag24
