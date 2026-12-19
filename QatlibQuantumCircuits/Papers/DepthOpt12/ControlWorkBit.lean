module

public import QatlibQuantumCircuits.Papers.DepthOpt12.ControlSites
public import QatlibQuantumCircuits.Papers.DepthOpt12.ControlledPhases
import Mathlib.Tactic.FinCases

/-!
# One reusable clean bit for all controlled T gates

A diagonal action on the clean columns suffices. The output row may be
arbitrary, in particular the work bit may be high on that row.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.DepthOpt12.Control

open Hardware Figures Check Qatlib.Foundations.PureStateMath Matrix ExactCT14 ExactCT14.CT

variable {W A : Type*}

def workSites (i : W) (a : A) : Fin 3 ↪ Line W A where
  toFun := ![flag,data i,aux a]
  inj' := by
    intro j k
    fin_cases j <;> fin_cases k <;> simp [flag,data,aux]

theorem fig10_amplitudes (ψ : QState (Reg 3)) (h : ∀ y, y 2 = true → ψ y = 0)
    (x : Reg 3) :
    ApplyGate (matrix fig10) ψ x = (if x 0 && x 1 then ζ else 1) * ψ x := by
  rw [ApplyGate,mulVec,dotProduct,Finset.sum_eq_single x]
  · cases e : x 2
    · rw [fig10_action _ _ e,ite_eq_left rfl]
    · simp [h x e]
  · intro y _ hy
    cases e : y 2
    · rw [fig10_action _ _ e,ite_eq_right (Ne.symm hy),zero_mul]
    · simp [h y e]
  · simp

theorem work_slice (ψ : State W) (x : Register (Line W A)) (i : W) (a : A)
    (y : Reg 3) (hy : y 2 = true) : (load ψ ∘ patch (workSites i a) x) y = 0 := by
  classical
  have h : ¬Clean (patch (workSites i a) x y) := by
    intro hc
    have he : patch (workSites i a) x y (workSites i a 2) = false := hc a
    rw [patch_apply,hy] at he
    contradiction
  simp [load,h]

variable [DecidableEq W] [DecidableEq A] [Fintype W] [Fintype A]

theorem controlled_t (i : W) (a : A) :
    Implements (placeLayers (workSites i a) fig10.phases) (gate ⟨i,.t⟩) := by
  apply single
  intro ψ x
  rw [place_flat,place_action,fig10_checked.action]
  change ApplyGate (matrix fig10) _ _ = _
  rw [fig10_amplitudes _ (work_slice ψ x i a)]
  simp only [Function.comp_apply,patch_self,localMat,Op.mat,t_apply,ph]
  change (if x flag && x (data i) then ζ else 1) * load ψ x =
    if x flag then (if x (data i) then ζ * load ψ (Function.update x (data i) (x (data i)))
      else load ψ (Function.update x (data i) (x (data i)))) else load ψ x
  rw [Function.update_eq_self]
  cases x flag <;> cases x (data i) <;> simp

end QatlibQuantumCircuits.DepthOpt12.Control
