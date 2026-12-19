module

public import QatlibQuantumCircuits.Papers.DepthOpt12.CliffordParts
public import QatlibQuantumCircuits.Papers.DepthOpt12.PhaseKey
import Mathlib.Tactic.LinearCombination

/-!
# Exact restoration of a Clifford+T global phase

The product (H P†)³ supplies one negative eighth turn. A nontrivial scalar
therefore separates exact depths even though the phase comparison key agrees.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.DepthOpt12.Hardware

open Matrix Qatlib.Foundations.PureStateMath ExactCT14 ExactCT14.CT Complex
open scoped ComplexConjugate

/-- The two diagonal entries of P. -/
theorem phase_diagonal : S = diagonal (fun b : Bool => if b then I else 1) := by
  ext i j
  rw [← applyGate_eq_mulVec_ket S j i,s_apply]
  cases i <;> cases j <;> simp [ph,Ket]

private def rawH : Matrix Bool Bool ℂ :=
  Matrix.of fun a b => if a && b then (-1:ℂ) else 1

private theorem raw_cube : (rawH * Sᴴ)^3 = (2*(1-I)) • (1 : Matrix Bool Bool ℂ) := by
  rw [phase_diagonal]
  ext i j
  cases i <;> cases j <;>
    simp [pow_succ,mul_apply,rawH,one_apply] <;>
    first | ring1 | (ring_nf; simp only [I_sq]; ring)

private theorem root_cube : (rTwo⁻¹)^3 * (2*(1-I)) = conj ζ := by
  have h : rTwo * ζ = 1+I := by
    rw [phase_formula]
    linear_combination (1+I)/2 * rTwo_sq
  have g := congrArg (starRingEnd ℂ) h
  rw [map_mul,conj_rTwo,map_add,map_one,conj_I,← sub_eq_add_neg] at g
  rw [inv_pow,← div_eq_inv_mul,div_eq_iff (pow_ne_zero _ rTwo_ne),mul_comm (conj ζ),pow_succ,rTwo_sq,mul_assoc,g]

/-- The phase identity of §4, including its sign. -/
theorem hp_cube : (Hadamard * Sᴴ)^3 = conj ζ • (1 : Matrix Bool Bool ℂ) := by
  have hh : Hadamard = rTwo⁻¹ • rawH := by ext; rfl
  rw [hh, Matrix.smul_mul,smul_pow,raw_cube,smul_smul,root_cube]

variable {W : Type*} [DecidableEq W] [Fintype W]

/-- Constant local matrices lift multiplicatively on any one wire. -/
def onWire (i : W) : Matrix Bool Bool ℂ →* Matrix (Register W) (Register W) ℂ where
  toFun M := (target i).lift (fun _ => M)
  map_one' := by
    apply Matrix.mulVec_injective
    funext ψ x
    change ApplyGate _ ψ x = _
    rw [Wire.apply,ApplyGate,one_mulVec,one_mulVec]
    exact congrArg ψ ((target i).write_read x)
  map_mul' := by
    intro A B
    apply Matrix.mulVec_injective
    funext ψ x
    rw [← mulVec_mulVec]
    change ApplyGate _ _ _ = ApplyGate _ (ApplyGate _ _) _
    rw [Wire.apply,Wire.apply,Wire.slice_apply _ _ (by intros; rfl),applyGate_mul]

theorem onWire_scalar (i : W) (z : ℂ) :
    onWire i (z • (1 : Matrix Bool Bool ℂ)) = z • (1 : Matrix (Register W) (Register W) ℂ) := by
  apply Matrix.mulVec_injective
  funext ψ x
  change ApplyGate ((target i).lift _) ψ x = _
  rw [Wire.apply,ApplyGate,Matrix.smul_mulVec,Matrix.smul_mulVec,one_mulVec,one_mulVec]
  exact congrArg (fun v => z*v) (congrArg ψ ((target i).write_read x))

/-- A block of six primitives, written in matrix order. -/
def correction (i : W) : List (Instr W) := List.replicate 3 [⟨i,.h⟩,⟨i,.pd⟩] |>.flatten

theorem correction_eq (i : W) :
    (value (correction i)).val = conj ζ • (1 : Matrix (Register W) (Register W) ℂ) := by
  let u : List (Instr W) := [⟨i,.h⟩,⟨i,.pd⟩]
  have e : value (correction i) = (value u)^3 := by
    rw [show correction i = u++u++u from rfl,product_append,product_append,pow_succ,pow_two]
  have eq : (value u).val = onWire i (Hadamard * Sᴴ) := by
    rw [map_mul]
    unfold u
    rw [product_cons,product_cons,product_nil,mul_one]
    rfl
  rw [e,pow_succ,pow_two]
  change (value u).val * (value u).val * (value u).val = _
  rw [eq,← pow_two,← pow_succ,← map_pow,hp_cube,onWire_scalar]

/-- Correct any known global phase ω^k by prefixing a positive word on the
chosen wire, paying six gates per eighth turn. -/
theorem restore (i : W) (k : ℕ) (U : Matrix (Register W) (Register W) ℂ) :
    let w := (List.replicate k (correction i)).flatten
    w.length = 6*k ∧ (value w).val * (ζ^k • U) = U := by
  induction k with
  | zero => simp
  | succ k ih =>
    dsimp only at ih ⊢
    rw [List.replicate_succ,List.flatten_cons,List.length_append,ih.1,product_append]
    constructor
    · rw [Nat.mul_succ,Nat.add_comm]
      rfl
    · change (value (correction i)).val * _ * _ = _
      rw [correction_eq,pow_succ',← smul_smul,Matrix.smul_mul,Matrix.one_mul,
        Matrix.smul_mul, Matrix.mul_smul,smul_smul,phase_norm,one_smul,ih.2]

end QatlibQuantumCircuits.DepthOpt12.Hardware
