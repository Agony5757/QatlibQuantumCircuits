module

public import QatlibQuantumCircuits.Papers.DepthOpt12.ControlWorkBit

/-!
# Two controlled-gate constructions in Theorem 1

The first uses the gate matrix of the paper. The second uses Figures 12
and 13 for the T-depth estimate. We include the exact cost of correcting
Figure 12 in the latter construction.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.DepthOpt12.Control

open Hardware Figures Check Qatlib.Foundations.PureStateMath ExactCT14.CT

/-- The four rows of A in Theorem 1. -/
def gateCost (x : Bill) : Bill :=
  ⟨2*x.had+2*x.cnot+4*x.t,2*x.had+2*x.t,
    x.had+2*x.phase+6*x.cnot+12*x.t,2*x.had+3*x.phase+7*x.cnot+9*x.t⟩

def stageCost (x : Bill) : ℕ := x.had+2*x.phase+3*x.cnot+5*x.t

/-- Include the additional Clifford costs for the faster schedule. -/
def charges (fast : Bool) (x : Bill) : Bill :=
  if fast then (gateCost x).plus ⟨6*x.had,3*x.had,2*x.had+x.cnot,0⟩ else gateCost x

def stages (fast : Bool) (x : Bill) : ℕ :=
  if fast then stageCost x else stageCost x + x.had + x.cnot

theorem charges_plus (fast : Bool) (x y : Bill) :
    charges fast (x.plus y) = (charges fast x).plus (charges fast y) := by
  cases fast <;> simp [charges,gateCost,Bill.plus] <;> omega

theorem stages_plus (fast : Bool) (x y : Bill) :
    stages fast (x.plus y) = stages fast x + stages fast y := by
  cases fast <;> simp [stages,stageCost,Bill.plus] <;> omega

def prefixLayers : Layers (Fin 2) := (correction (0 : Fin 2)).map fun g => [g]

theorem prefix_budget : Budget prefixLayers ⟨3,3,0,0⟩ 0 := by
  refine ⟨?_,rfl,rfl⟩
  intro l hl
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp hl
  exact ⟨by simp,by simp⟩

def hLayers (fast : Bool) : Layers (Fin 2) :=
  if fast then prefixLayers ++ fig12.phases else fig5a.phases

def cxLayers (fast : Bool) : Layers (Fin 3) :=
  if fast then fig13.phases else fig7a.phases

theorem h_exact (fast : Bool) :
    (value (hLayers fast).flatten).val = Figures.control Hadamard := by
  cases fast
  · change (value fig5a.phases.flatten).val = _
    rw [fig5a_checked.action]
    exact fig5a_action
  · change (value (prefixLayers ++ fig12.phases).flatten).val = _
    rw [List.flatten_append,product_append,fig12_checked.action,← product_append]
    exact fig12_corrected

theorem cx_exact (fast : Bool) : (value (cxLayers fast).flatten).val = matrix fig13 := by
  cases fast
  · change (value fig7a.phases.flatten).val = _
    rw [fig7a_checked.action]
    exact toffoli_equal.symm
  · exact congrArg Subtype.val fig13_checked.action

variable {W A : Type*}

/-- Substitute a diagram for one instruction. A work bit is requested
only in the two paid cases. -/
def replace (fast : Bool) : (g : Instr W) → (0 < (price g).t → A) → Layers (Line W A)
  | ⟨i,.h⟩,_ => placeLayers (sites i) (hLayers fast)
  | ⟨i,.p⟩,_ => placeLayers (sites i) fig5b.phases
  | ⟨i,.pd⟩,_ => backwards (placeLayers (sites i) fig5b.phases)
  | ⟨i,.t⟩,bit => placeLayers (workSites i (bit Nat.zero_lt_one)) fig10.phases
  | ⟨i,.td⟩,bit => backwards (placeLayers (workSites i (bit Nat.zero_lt_one)) fig10.phases)
  | ⟨i,.cx j⟩,_ => placeLayers (doubleSites j.val i j.property) (cxLayers fast)

variable [DecidableEq W] [DecidableEq A] [Fintype W] [Fintype A]

theorem replace_budget (fast : Bool) (g : Instr W) (bit : 0 < (price g).t → A) :
    Budget (replace fast g bit) (charges fast (price g)) (stages fast (price g)) := by
  obtain ⟨i,g⟩ := g
  cases g with
  | h =>
    cases fast
    · exact fig5a_checked.budget.embed (sites i)
    · exact (prefix_budget.join fig12_checked.budget).embed (sites i)
  | p => cases fast <;> exact fig5b_checked.budget.embed (sites i)
  | pd => cases fast <;> exact (fig5b_checked.budget.embed (sites i)).back
  | t => cases fast <;> exact fig10_checked.budget.embed (workSites i (bit Nat.zero_lt_one))
  | td => cases fast <;> exact (fig10_checked.budget.embed (workSites i (bit Nat.zero_lt_one))).back
  | cx j =>
    cases fast
    · exact fig7a_checked.budget.embed (doubleSites j.val i j.property)
    · exact fig13_checked.budget.embed (doubleSites j.val i j.property)

end QatlibQuantumCircuits.DepthOpt12.Control
