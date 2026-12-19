module

public import QatlibQuantumCircuits.Papers.DepthOpt12.Instruction
public import Qatlib.Concepts.Circuit.Words.CircuitLang.QueryWords

/-!
# Critical-path synthesis in the actual instruction set

The output consists of disjoint-support layers and hence a concrete circuit.
The order of matrix factors is reversed exactly once in Qatlib's chronological
representation. Gate count and minimum depth are separate conclusions.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.DepthOpt12.Hardware

open Matrix Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.CircuitLang.QueryWords

variable {W : Type*} [DecidableEq W] [Fintype W]

/-- Actual matrix product of a primitive word. -/
abbrev value (w : List (Instr W)) := (device W).value w

/-- Word inversion at fixed supports. -/
def dagger (w : List (Instr W)) := (w.map inverse).reverse

theorem dagger_value (w : List (Instr W)) : value (dagger w) = (value w)⁻¹ := by
  change ((dagger w).map gate).prod = (w.map gate).prod⁻¹
  simp only [dagger,List.map_reverse,List.map_map,Function.comp_def,gate_inverse]
  simpa only [List.map_map,Function.comp_def] using (List.prod_inv_reverse (w.map gate)).symm

theorem dagger_layer {w : List (Instr W)} (h : (device W).Layer w) :
    (device W).Layer (dagger w) := by
  refine ⟨by simpa [dagger] using h.1,?_⟩
  rw [dagger,List.pairwise_reverse,List.pairwise_map]
  apply h.2.imp
  intro a b hd
  change Disjoint (footprint (inverse b)) (footprint (inverse a))
  rw [inverse_footprint,inverse_footprint]
  exact Disjoint.symm hd

/-- The actual finite alphabet of legal layer matrices is closed under inversion. -/
theorem closed (W : Type*) [Fintype W] [DecidableEq W] :
    ∀ g ∈ allowed (device W).catalogue, g⁻¹ ∈ allowed (device W).catalogue := by
  intro g hg
  obtain ⟨u,hu,rfl⟩ := ((device W).catalogue_ok g).mp hg
  exact ((device W).catalogue_ok _).mpr ⟨dagger u,dagger_layer hu,dagger_value u⟩

/-- A chronological Qatlib circuit whose matrices are precisely the selected primitives. -/
def compile (w : List (Instr W)) : Circuit (Register W) :=
  w.reverse.map fun g => Step.gate (gate g).val

theorem compile_ok (w : List (Instr W)) :
    IsUnitaryCircuit (compile w) ∧ QueryCount (compile w) = 0 ∧ GateCount (compile w) = w.length ∧
    Denote 1 (compile w) = (value w).val := by
  induction w with
  | nil => simp [compile,denote_nil,value]
  | cons g w ih =>
    obtain ⟨hu,hq,hg,hd⟩ := ih
    have h : compile (g::w) = compile w ++ [Step.gate (gate g).val] := by simp [compile]
    rw [h,isUnitaryCircuit_append,queryCount_append,gateCount_append,denote_append]
    simp only [isUnitaryCircuit_gate,hu,hq,hg,hd,queryCount_gate,gateCount_gate,
      queryCount_nil,gateCount_nil,denote_gate,denote_nil,one_mul]
    refine ⟨⟨trivial,(gate g).property,by simp⟩,?_,?_,?_⟩ <;> trivial

theorem run_value (w : List (Instr W)) (ψ : QState (Register W)) :
    Run 1 (compile w) ψ = ApplyGate (value w).val ψ := by
  rw [run_denote,(compile_ok w).2.2.2]

open scoped Classical

/-- Successful bounded search has an actual layer realization with minimal
dependency depth over all primitive words, and exact Qatlib execution. -/
theorem critical_minimum {cap : ℕ} {U : unitaryGroup (Register W) ℂ}
    {w : List (unitaryGroup (Register W) ℂ)} (hit : search (device W).catalogue U cap = some w) :
    ∃ ls : List (List (Instr W)), (∀ u ∈ ls, (device W).Layer u) ∧
      ls.length = w.length ∧ w.length ≤ cap ∧ (device W).Depth ls.flatten w.length ∧
      (∀ ψ, Run 1 (compile ls.flatten) ψ = ApplyGate U.val ψ) ∧
      ∀ (v : List (Instr W)) (d : ℕ), (device W).Depth v d → value v = U → w.length ≤ d := by
  obtain ⟨ls,e,hl,hv,hd,hc,hmin⟩ := (device W).minimum hit
  refine ⟨ls,hl,by rw [← e,List.length_map],hc,hd,?_,hmin⟩
  intro ψ
  rw [run_value,show value ls.flatten = U from hv]

/-- The corrected bounded search rejects precisely when the target cannot be
implemented in the prescribed primitive critical depth. -/
theorem critical_failure (cap : ℕ) (U : unitaryGroup (Register W) ℂ) :
    search (device W).catalogue U cap = none ↔
      ¬ ∃ w : List (Instr W), (device W).Depth w cap ∧ value w = U :=
  (device W).failure_iff U cap

end QatlibQuantumCircuits.DepthOpt12.Hardware
