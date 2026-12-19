module

public import QatlibQuantumCircuits.Papers.ExactCT14.Controls

/-!
# A reversible phase test with a clean ancilla

The four phases use the successive target parities z, z⊕x, z⊕x⊕y, z⊕y.
The surrounding Hadamards turn the diagonal phase into a relative-phase AND.
Its inverse cancels that relative phase, including on superpositions of inputs.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ExactCT14.CT.Prim

open Complex

variable {α : Type*}

def signed (inv : Bool) : List (Prim α) := if inv then tInv else [.t]

private def signPhase (inv : Bool) := if inv then -ζ^3 else ζ

private theorem run_signed (x : α → Bool) (inv : Bool) (v : Vec) :
    run x (signed inv) v = ph (signPhase inv) v := by
  cases inv <;> simp [signed,signPhase,run_tInv]

def diagonalWord (inv : Bool) (s t : Test α) : List (Prim α) :=
  signed inv ++ controlled s ++ signed (!inv) ++ controlled t ++
  signed inv ++ controlled s ++ signed (!inv) ++ controlled t

/-- The relative phase of a true conjunction for the two directions. -/
def factor (inv : Bool) : ℂ := if inv then I else -I

private theorem sign_cancel (inv : Bool) : signPhase inv * signPhase (!inv) = 1 := by
  cases inv <;> simp only [signPhase,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,
    ite_true,← conj_phase]
  · rw [mul_comm,phase_norm]
  · exact phase_norm

private theorem sign_square (inv : Bool) : signPhase inv * signPhase inv = -factor inv := by
  cases inv
  · simp [signPhase,factor,← pow_two,phase_sq]
  · simp only [signPhase,factor,ite_true,← conj_phase,← pow_two,← map_pow,phase_sq,conj_I]

private theorem diag_action (x : α → Bool) (inv : Bool) (s t : Test α) (v : Vec) (z : Bool) :
    run x (diagonalWord inv s t) v z = if s.on x && t.on x then
      (if z then -factor inv else factor inv) * v z else v z := by
  have h := sign_cancel inv
  have g : signPhase (!inv) * signPhase inv = 1 := (mul_comm _ _).trans h
  have h2 := sign_square inv
  have g2 : signPhase (!inv) * signPhase (!inv) = factor inv := by
    rw [sign_square]
    cases inv <;> simp [factor]
  simp only [diagonalWord, run_append, run_signed, run_controlled]
  cases hs : s.on x <;> cases ht : t.on x <;> cases z <;>
    simp [toggle,ph,← mul_assoc,h,g,h2,g2]

/-- Compute or uncompute the conjunction in a target bit. -/
def relative (inv : Bool) (s t : Test α) : List (Prim α) :=
  [.h] ++ diagonalWord inv s t ++ [.h]

theorem relative_length (inv : Bool) (s t : Test α) : (relative inv s t).length ≤ 32 := by
  have := controlled_length s
  have := controlled_length t
  cases inv <;> simp [relative,diagonalWord,signed,tInv] <;> omega

/-- On a true test the target is toggled with the indicated relative phase.
On a false test the whole operation is identity. -/
theorem run_relative (x : α → Bool) (inv : Bool) (s t : Test α) (v : Vec) :
    run x (relative inv s t) v =
      if s.on x && t.on x then (fun z => factor inv * toggle true v z) else v := by
  simp only [relative,run_append,run_h,run_nil]
  split
  next e =>
    have key : run x (diagonalWord inv s t) (mix v) =
        mix (fun z => factor inv * toggle true v z) := by
      funext z
      rw [diag_action,ite_eq_left e]
      cases z <;> simp [mix,toggle] <;> ring
    rw [key,mix_twice]
  next e =>
    have key : run x (diagonalWord inv s t) (mix v) = mix v := by
      funext z
      rw [diag_action,ite_eq_right e]
    rw [key,mix_twice]

/-- Phase the auxiliary target between computation and uncomputation. -/
def mark (s t : Test α) : List (Prim α) := relative true s t ++ [.t] ++ relative false s t

theorem mark_length (s t : Test α) : (mark s t).length ≤ 65 := by
  have a := relative_length true s t
  have b := relative_length false s t
  simp only [mark,List.length_append,List.length_singleton]
  omega

/-- With an initial zero on the target, both output amplitudes are exact.
The low amplitude acquires T precisely on the conjunction and the high one vanishes. -/
theorem mark_clean (x : α → Bool) (s t : Test α) (z : ℂ) (b : Bool) :
    run x (mark s t) (fun u => if u then 0 else z) b =
      if b then 0 else if s.on x && t.on x then ζ*z else z := by
  simp only [mark,run_append,run_t,run_nil,run_relative]
  cases h : s.on x && t.on x <;> cases b <;> simp [ph,factor,toggle]
  linear_combination -(ζ*z) * I_sq

end QatlibQuantumCircuits.ExactCT14.CT.Prim
