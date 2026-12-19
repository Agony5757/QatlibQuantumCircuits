module

public import QatlibQuantumCircuits.Papers.ExactCT14.LocalGate
import Mathlib.Tactic.LinearCombination

/-!
# Exact controlled exchange and Hadamard

A negative control uses an unconditional X and a CNOT. A controlled Hadamard
is the conjugate of that exchange by H S H T. These are equalities of the
actual two complex amplitudes, including the overall phase.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ExactCT14.CT

open Complex

/-- A single bit test, or an unconditional control. -/
inductive Test (α : Type*) where
  | always
  | bit (i : α) (value : Bool)

variable {α : Type*}

/-- Whether the control condition holds. -/
def Test.on (x : α → Bool) : Test α → Bool
  | .always => true
  | .bit i value => x i == value

namespace Prim

/-- Pauli X expressed using just the generating gates. -/
def flipWord : List (Prim α) := [.h,.s,.s,.h]

theorem toggle_false (v : Vec) : toggle false v = v := by funext b; simp [toggle]

theorem toggle_twice (v : Vec) : toggle true (toggle true v) = v := by
  funext b; simp [toggle]

theorem run_flip (x : α → Bool) (v : Vec) :
    run x flipWord v = toggle true v := by
  have e : ph I (ph I (mix v)) = mix (toggle true v) := by
    funext b
    cases b
    · simp [ph,mix,toggle]; ring
    · simp [ph,mix,toggle,← mul_assoc,← pow_two,I_sq]; ring
  simp only [flipWord,run_h,run_s,run_nil,e,mix_twice]

/-- A control of either polarity. -/
def controlled : Test α → List (Prim α)
  | .always => flipWord
  | .bit i true => [.cx i]
  | .bit i false => flipWord ++ [.cx i]

theorem controlled_length (s : Test α) : (controlled s).length ≤ 5 := by
  cases s with
  | always => simp [controlled,flipWord]
  | bit i b => cases b <;> simp [controlled,flipWord]

theorem run_controlled (x : α → Bool) (s : Test α) (v : Vec) :
    run x (controlled s) v = toggle (s.on x) v := by
  cases s with
  | always => exact run_flip _ _
  | bit i b =>
    cases b
    · rw [controlled,run_append,run_flip]
      cases e : x i <;> simp [Test.on,e,toggle_false,toggle_twice]
    · simp [controlled,Test.on]

/-- T inverse expanded into positive phases. -/
def tInv : List (Prim α) := [.t,.s,.s,.s]

theorem run_tInv (x : α → Bool) (v : Vec) :
    run x tInv v = ph (-ζ^3) v := by
  funext b
  cases b
  · simp [tInv,ph]
  · simp only [tInv,run_s,run_t,run_nil,ph,ite_true]
    rw [← mul_assoc I,← pow_two,I_sq,← phase_sq]
    ring

/-- Conjugating basis change. -/
def basis : List (Prim α) := [.h,.s,.h,.t]

/-- The inverse basis change, also in positive phases. -/
def basisInv : List (Prim α) := tInv ++ [.h,.s,.s,.s,.h]

private theorem cancelPh (v : Vec) : ph ζ (ph (-ζ^3) v) = v := by
  funext b
  cases b
  · simp [ph]
  · simp only [ph,ite_true]
    rw [← mul_assoc,← conj_phase,mul_comm ζ,phase_norm,one_mul]

private theorem fourS (v : Vec) : ph I (ph I (ph I (ph I v))) = v := by
  funext b
  cases b
  · simp [ph]
  · simp [ph,← mul_assoc,← pow_two,I_sq]

theorem basis_cancel (x : α → Bool) (v : Vec) :
    run x basis (run x basisInv v) = v := by
  rw [basisInv,run_append,run_tInv]
  simp only [basis,run_h,run_s,run_t,run_nil,cancelPh,mix_twice,fourS]

private theorem intertwine (v : Vec) :
    mix (ph I (mix (ph ζ (toggle true v)))) = ph I (mix (ph ζ v)) := by
  have h : ζ * rTwo = 1 + I := by
    rw [phase_formula]
    linear_combination (1+I)/2 * rTwo_sq
  have f : ζ * (1-I) = rTwo := by
    rw [phase_formula]
    linear_combination -(rTwo/2) * I_sq
  funext b
  cases b
  · simp [mix,ph,toggle]
    rw [← mul_div_assoc, ← add_div]
    apply congrArg (fun z => z / rTwo)
    apply (div_eq_iff rTwo_ne).mpr
    linear_combination v false * f - v true * h
  · simp [mix,ph,toggle]
    rw [← mul_div_assoc, ← sub_div, ← mul_div_assoc]
    apply congrArg (fun z => z / rTwo)
    apply (div_eq_iff rTwo_ne).mpr
    linear_combination I * v false * f + I * v true * h + (v true + ζ*v false) * I_sq

/-- Conjugation sends X exactly to H. -/
theorem basis_flip (x : α → Bool) (v : Vec) :
    run x basis (toggle true v) = mix (run x basis v) := by
  simp only [basis,run_h,run_s,run_t,run_nil,mix_twice]
  exact intertwine v

/-- A controlled H using one controlled-X word. -/
def controlledH (s : Test α) : List (Prim α) := basis ++ controlled s ++ basisInv

theorem run_controlledH (x : α → Bool) (s : Test α) (v : Vec) :
    run x (controlledH s) v = if s.on x then mix v else v := by
  rw [controlledH,run_append,run_append,run_controlled]
  split
  next e => rw [e,basis_flip,basis_cancel]
  next e => rw [Bool.eq_false_iff.mpr e,toggle_false,basis_cancel]

theorem controlledH_length (s : Test α) : (controlledH s).length ≤ 18 := by
  have := controlled_length s
  simp only [controlledH,List.length_append]
  change 4 + _ + 9 ≤ 18
  omega

end Prim

end QatlibQuantumCircuits.ExactCT14.CT
