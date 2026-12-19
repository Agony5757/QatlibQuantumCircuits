module

public import QatlibQuantumCircuits.Papers.Hopps25.Placement
public import QatlibQuantumCircuits.Papers.Hopps25.Amplitude

/-!
# Parameter-independent hardware implementation
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.Hopps25

open BinaryCircuit CnotHoles23 Matrix
open Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CircuitLang.QueryWords

variable {n : ℕ} {H : Type*} {J : Job (Fin n) H}

def program (w : Word (Fin n) H) (δ θ : H → ℝ) :=
  physical (fun h => rotate (δ h) (θ h)) w

theorem Job.Realizes.cost {w : Word (Fin n) H} (h : J.Realizes w) (δ θ : H → ℝ) :
    IsUnitaryCircuit (program w δ θ) ∧ QueryCount (program w δ θ) = 0 ∧
    GateCount (program w δ θ) = (cnotList w).length + J.terms.length := by
  have he : (cuts w).length = J.terms.length := by
    simpa [names] using (h.2.2.map Prod.fst).length_eq
  rw [← he]
  exact physical_cost _ (fun _ => rotate_unitary _ _) _

theorem Job.Realizes.action {w : Word (Fin n) H} (h : J.Realizes w) (hi : J.start = 1)
    (δ θ : H → ℝ) (ψ : QState (Reg n)) (x : Bits (Fin n)) :
    Run 1 (program w δ θ) ψ (decode (J.goal *ᵥ x)) =
      cis (phaseSum δ θ J.terms x) * ψ (decode x) := by
  obtain ⟨_,hg,hp⟩ := h
  rw [hi,mul_one] at hg
  rw [hi] at hp
  rw [← hg,← phase_perm δ θ hp]
  exact physical_phase _ _ _ _ _

theorem substitute {u v : Word (Fin n) H} (hu : J.Realizes u) (hv : J.Realizes v)
    (hi : J.start = 1) (δ θ : H → ℝ) (ψ : QState (Reg n)) :
    Run 1 (program u δ θ) ψ = Run 1 (program v δ θ) ψ := by
  funext y
  obtain ⟨x,hx⟩ := output_onto (cnotList u) (encode y)
  have hg := hu.2.1
  rw [hi,mul_one] at hg
  rw [hg] at hx
  have he := (hu.action hi δ θ ψ x).trans (hv.action hi δ θ ψ x).symm
  rwa [hx,decode_encode] at he

/-- One compiled placement works simultaneously for all parameters. -/
theorem uniform_implementation {gs : List (Cnot (Fin n))} (h : J.Accepts gs) (hi : J.start = 1) :
    ∃ w, cnotList w = gs ∧ J.Realizes w ∧ ∀ δ θ : H → ℝ,
      IsUnitaryCircuit (program w δ θ) ∧ QueryCount (program w δ θ) = 0 ∧
      GateCount (program w δ θ) = gs.length + J.terms.length ∧
      ∀ ψ x, Run 1 (program w δ θ) ψ (decode (J.goal *ᵥ x)) =
        cis (phaseSum δ θ J.terms x) * ψ (decode x) := by
  obtain ⟨w,rfl,hw⟩ := (accepts_iff J gs).mp h
  exact ⟨w,rfl,hw,fun δ θ =>
    ⟨(hw.cost δ θ).1,(hw.cost δ θ).2.1,(hw.cost δ θ).2.2,hw.action hi δ θ⟩⟩

end QatlibQuantumCircuits.Hopps25
