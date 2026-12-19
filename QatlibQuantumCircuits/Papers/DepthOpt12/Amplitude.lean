module

public import QatlibQuantumCircuits.Papers.DepthOpt12.GlobalPhase
public import QatlibQuantumCircuits.Papers.ExactCT14.SmallNorm
import Mathlib.Tactic.LinearCombination

/-!
# Exact amplitude arithmetic for the diagrams in §6

A basis column is evaluated with integer coefficients in ascending powers of
the T phase. Each Hadamard contributes one common √2 denominator. All the
local equations are identities in the same complex scalars as the circuit.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DepthOpt12.Check

open Qatlib.Foundations.PureStateMath ExactCT14 ExactCT14.CT Matrix Complex
open scoped ComplexConjugate

abbrev Q := Coeff

def zero : Q := ⟨0,0,0,0⟩
def one : Q := ⟨1,0,0,0⟩
def plus (x y : Q) : Q := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩
def minus (x : Q) : Q := ⟨-x.a,-x.b,-x.c,-x.d⟩
def timesT (x : Q) : Q := ⟨-x.d,x.a,x.b,x.c⟩
def timesTd (x : Q) : Q := ⟨x.b,x.c,x.d,-x.a⟩
def timesP (x : Q) : Q := ⟨-x.c,-x.d,x.a,x.b⟩
def timesPd (x : Q) : Q := ⟨x.c,x.d,-x.a,-x.b⟩

@[simp] theorem zero_val : zero.val = 0 := by simp [zero,Coeff.val,coord]
@[simp] theorem one_val : one.val = 1 := by simp [one,Coeff.val,coord]

@[simp] theorem plus_val (x y : Q) : (plus x y).val = x.val + y.val := by
  simp only [Coeff.val,plus,coord]; push_cast; ring

@[simp] theorem minus_val (x : Q) : (minus x).val = -x.val := by
  simp only [Coeff.val,minus,coord]; push_cast; ring

@[simp] theorem timesT_val (x : Q) : (timesT x).val = ζ * x.val := by
  simp only [Coeff.val,timesT,coord]
  push_cast
  linear_combination -(x.d:ℂ)*phase_four

@[simp] theorem timesTd_val (x : Q) : (timesTd x).val = conj ζ * x.val := by
  have h : timesT (timesTd x) = x := by cases x; simp [timesT,timesTd]
  have e := congrArg Coeff.val h
  rw [timesT_val] at e
  rw [← e,← mul_assoc,phase_norm,one_mul]

@[simp] theorem timesP_val (x : Q) : (timesP x).val = I * x.val := by
  change (timesT (timesT x)).val = _
  rw [timesT_val,timesT_val,← mul_assoc,← pow_two,phase_sq]

@[simp] theorem timesPd_val (x : Q) : (timesPd x).val = -I * x.val := by
  change (timesTd (timesTd x)).val = _
  rw [timesTd_val,timesTd_val,← mul_assoc,← map_mul,← pow_two,phase_sq,conj_I]

/-- Multiply by a power of √2 without numerical evaluation. -/
def scale : ℕ → Q → Q
  | 0,x => x
  | n+1,x => plus (timesT (scale n x)) (timesTd (scale n x))

theorem scale_val (n : ℕ) (x : Q) : (scale n x).val = rTwo^n * x.val := by
  induction n with
  | zero => simp [scale]
  | succ n ih =>
    rw [scale,plus_val,timesT_val,timesTd_val,ih,conj_phase,pow_succ,rTwo_as_phase]
    ring

/-- Coefficient comparison has an elementary soundness proof. -/
def same (x y : Q) := x.a == y.a && x.b == y.b && x.c == y.c && x.d == y.d

theorem same_eq {x y : Q} (h : same x y) : x = y := by
  cases x; cases y
  simp [same] at h
  grind

private theorem adj_phase (U : Matrix Bool Bool ℂ) (z : ℂ)
    (hu : U ∈ unitaryGroup Bool ℂ) (hz : conj z * z = 1)
    (ha : ∀ v, ApplyGate U v = ph z v) (v : Vec) : ApplyGate Uᴴ v = ph (conj z) v := by
  have e := mem_unitaryGroup_iff'.mp hu
  rw [star_eq_conjTranspose] at e
  have f : ApplyGate U (ph (conj z) v) = v := by
    rw [ha]
    funext b
    cases b
    · simp [ph]
    · change z * (conj z * v true) = v true
      rw [← mul_assoc,mul_comm z,hz,one_mul]
  calc
    _ = ApplyGate Uᴴ (ApplyGate U (ph (conj z) v)) := by rw [f]
    _ = _ := by rw [← applyGate_mul,e];simp

theorem act_td (v : Vec) : ApplyGate Tᴴ v = ph (conj ζ) v :=
  adj_phase T ζ (Prim.unitary (fun _ : Unit => true) .t) phase_norm t_apply v

theorem act_pd (v : Vec) : ApplyGate Sᴴ v = ph (-I) v := by
  rw [← conj_I]
  exact adj_phase S I (Prim.unitary (fun _ : Unit => true) .s)
    (by rw [conj_I,neg_mul,← pow_two,I_sq,neg_neg]) s_apply v

end QatlibQuantumCircuits.DepthOpt12.Check
