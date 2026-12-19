module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.Program

/-!
# Complete circuit obligations for diagonal synthesis
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ApproxDiag24

open BinaryCircuit CnotHoles23 Matrix
open Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Foundations.PureStateMath

variable {n : ℕ}

/-- The charged scalar can be applied to any one wire of a nonempty register. -/
theorem scalar_local (i : Fin n) (v : ℝ) :
    scalar n v = physicalGate i (Hopps25.rotate (v / (2*Real.pi)) 0) := by
  apply Matrix.mulVec_injective
  funext ψ y
  have he : (ψ ∘ decode) ∘ encode = ψ := by funext x; simp
  have h := on_logical_wire i (Hopps25.rotate (v / (2*Real.pi)) 0) (ψ ∘ decode)
  rw [he] at h
  change (scalar _ _ *ᵥ _) _ = ApplyGate _ _ _
  rw [h,Function.comp_apply,Hopps25.rotate_action,Function.comp_apply,decode_encode,
    scalar,mulVec_diagonal,cis_phase]
  have hx (b : ZMod 2) : Hopps25.phaseBit 0 b = 0 := by simp [Hopps25.phaseBit]
  rw [hx,add_zero,mul_div_cancel₀ _ (by positivity : (2:ℝ) * Real.pi ≠ 0)]

variable {V : Type*} [Fintype V] [DecidableEq V]

def Ready (S : Finset (Mask V)) (gs : List (Cnot V)) : Prop :=
  circuitParity gs = 1 ∧ ∀ r ∈ S, r ≠ 0 → Hopps25.Visits 1 gs r

theorem accepts (S : Finset (Mask V)) (gs : List (Cnot V)) :
    (job S).Accepts gs ↔ Ready S gs := by
  constructor
  · rintro ⟨_,he,h⟩
    refine ⟨by simpa [job] using he,fun r hr hn => ?_⟩
    have hp : (r,r) ∈ (job S).terms := by simp [job,Hopps25.table,hr,hn]
    exact h (r,r) hp
  · rintro ⟨he,h⟩
    refine ⟨fun g _ => g.distinct,by simpa [job] using he,?_⟩
    intro p hp
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hp
    have ht := Finset.mem_erase.mp (Finset.mem_toList.mp hs)
    exact h s ht.2 ht.1

theorem template_iff (S : Finset (Mask V)) (gs : List (Cnot V)) :
    Ready S gs ↔ ∃ w, cnotList w = gs ∧ (job S).Realizes w :=
  (accepts ..).symm.trans (Hopps25.accepts_iff ..)

def Built (S : Finset (Mask (Fin n))) (w : Template n) : Prop :=
  (job S).Realizes w ∧ ∀ a : Angles (Fin n),
    IsUnitaryCircuit (circuit a S w) ∧ QueryCount (circuit a S w) = 0 ∧
    GateCount (circuit a S w) = (cnotList w).length + (S.erase 0).card + 1 ∧
    ∀ ψ y, Run 1 (circuit a S w) ψ y = diag (restrict a S) (encode y) * ψ y

theorem build {S : Finset (Mask (Fin n))} {gs : List (Cnot (Fin n))} (h : Ready S gs) :
    ∃ w, cnotList w = gs ∧ Built S w := by
  obtain ⟨w,hw,hv⟩ := (template_iff ..).mp h
  exact ⟨w,hw,hv,fun a => ⟨(circuit_cost hv a).1,(circuit_cost hv a).2.1,
    (circuit_cost hv a).2.2,execute hv a⟩⟩

theorem approximation {S : Finset (Mask (Fin n))} {w : Template n} (h : Built S w)
    (f : Angles (Fin n)) :
    (∀ ψ y, Run 1 (circuit (coefficients f) S w) ψ y =
      diag (restrict (coefficients f) S) (encode y) * ψ y) ∧
    error (phase ∘ f) (diag (restrict (coefficients f) S)) ≤
      Real.sqrt (energy (coefficients f) Sᶜ) / 2 :=
  ⟨(h.2 _).2.2.2,target_bound f S⟩

end QatlibQuantumCircuits.ApproxDiag24
