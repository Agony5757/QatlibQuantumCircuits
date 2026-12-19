module

public import QatlibQuantumCircuits.Papers.DepthOpt12.ControlSemantics
public import QatlibQuantumCircuits.Papers.DepthOpt12.ControlledLetters
public import QatlibQuantumCircuits.Papers.DepthOpt12.Toffoli
import Mathlib.Tactic.FinCases

/-!
# Placement of a single controlled letter

A two-wire control diagram handles arbitrary one-bit matrices. The third
line of a Toffoli is the original target, with the original control in the
middle. These placements require no work bit.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.DepthOpt12.Control

open Hardware Figures Check Qatlib.Foundations.PureStateMath Matrix ExactCT14.CT

variable {W A : Type*}

def sites (i : W) : Fin 2 ↪ Line W A where
  toFun := ![flag,data i]
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [flag,data]

def doubleSites (j i : W) (h : j ≠ i) : Fin 3 ↪ Line W A where
  toFun := ![flag,data j,data i]
  inj' := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [flag,data,h,Ne.symm h]

/-- The usual two branch definition agrees with a conditional target lift. -/
theorem control_at (M : Matrix Bool Bool ℂ) (ψ : QState (Reg 2)) (x : Reg 2) :
    ApplyGate (control M) ψ x =
      if x 0 then ApplyGate M (fun b => ψ (Function.update x 1 b)) (x 1) else ψ x := by
  have e : control M = (target (1 : Fin 2)).lift (fun y => if y 0 then M else 1) := by
    ext i j
    rw [Wire.entry,Figures.control,of_apply]
    have f : (Function.update i 1 (j 1) = j) ↔ i 0 = j 0 := by
      constructor
      · intro h
        simpa using congrFun h 0
      · intro h
        funext k
        fin_cases k <;> simp [h]
    simp only [target,f]
    split
    · rename_i h; rw [h]
    · rfl
  rw [e,Wire.apply]
  change ApplyGate (if x 0 then M else 1) (fun b => ψ (Function.update x 1 b)) (x 1) = _
  split
  · rfl
  · simp [ApplyGate]

variable [DecidableEq W] [DecidableEq A] [Fintype W] [Fintype A]

theorem controlled_site (i : W) (g : Op {j : W // j ≠ i}) (ls : Layers (Fin 2))
    (M : Matrix Bool Bool ℂ) (hm : ∀ x, g.mat x = M)
    (h : (value ls.flatten).val = control M) :
    Implements (A:=A) (placeLayers (sites i) ls) (gate ⟨i,g⟩) := by
  apply single
  intro ψ x
  rw [place_flat,place_action,h,control_at]
  have e (b : Bool) : (load ψ ∘ patch (sites i) x)
      (Function.update (x ∘ sites i) 1 b) = load ψ (Function.update x (data i) b) := by
    rw [Function.comp_apply,← patch_update,patch_self]
    rfl
  simp only [e,localMat,hm]
  change (if x flag then _ else load ψ (patch (sites i) x (x ∘ sites i))) = _
  rw [patch_self]
  rfl

theorem controlled_cx (j i : W) (h : j ≠ i) (ls : Layers (Fin 3))
    (he : (value ls.flatten).val = matrix fig13) :
    Implements (A:=A) (placeLayers (doubleSites j i h) ls) (gate (cx j i h)) := by
  apply single
  intro ψ x
  rw [place_flat,place_action,he,toffoli_amplitudes,toffoli,Function.comp_apply,
    ← patch_update,patch_self]
  simp only [localMat,cx,Op.mat,x_apply,toggle]
  change load ψ (Function.update x (data i) (x (data i) ^^ (x flag && x (data j)))) =
    if x flag then load ψ (Function.update x (data i) (x (data i) ^^ x (data j))) else load ψ x
  cases x flag <;> simp

end QatlibQuantumCircuits.DepthOpt12.Control
