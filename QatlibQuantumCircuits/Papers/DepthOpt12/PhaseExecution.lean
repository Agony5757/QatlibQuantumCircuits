module

public import QatlibQuantumCircuits.Papers.DepthOpt12.PhaseWord
public import QatlibQuantumCircuits.Papers.ExactCT14.Roots
public import Qatlib.Concepts.Circuit.Words.CircuitLang.QueryWords

/-!
# CNOT+T words on complex states

The bit labels are binary columns. CNOT is the permutation used in binary
elimination and T multiplies just the entries having a high target bit.
Qatlib's chronological execution and matrix denotation track the entire phase.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.DepthOpt12.Phase

open Matrix BinaryCircuit ExactCT14
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.CircuitLang.QueryWords
open scoped ComplexConjugate

variable {V : Type} [Fintype V] [DecidableEq V]

/-- One actual gate matrix on the binary computational basis. -/
def Gate.mat : Gate V → Matrix (Bits V) (Bits V) ℂ
  | .cx g => permMatrix (fun x => g.parity *ᵥ x)
  | .t i => diagonal (fun x : Bits V => ζ ^ (x i).val)

theorem cnot_involution (g : Cnot V) :
    Function.Involutive (fun x => g.parity *ᵥ x) := by
  intro x
  change g.parity *ᵥ (g.parity *ᵥ x) = x
  rw [mulVec_mulVec,g.parity_sq,one_mulVec]

theorem phase_pow_norm (n : ℕ) : ζ^n * conj (ζ^n) = 1 := by
  rw [map_pow,← mul_pow,mul_comm ζ,phase_norm,one_pow]

theorem Gate.unitary (g : Gate V) : g.mat ∈ unitaryGroup (Bits V) ℂ := by
  cases g with
  | cx g => exact permMatrix_unitary (cnot_involution g)
  | t i =>
    rw [mem_unitaryGroup_iff,star_eq_conjTranspose,Gate.mat]
    ext x y
    rw [diagonal_mul,conjTranspose_apply]
    by_cases h : y=x
    · subst y
      rw [diagonal_apply_eq,one_apply_eq,Complex.star_def,phase_pow_norm]
    · simp [h, one_apply,Ne.symm h]

theorem t_ket (i : V) (x : Bits V) :
    ApplyGate (Gate.t i).mat (Ket x) = (ζ ^ (x i).val) • Ket x := by
  funext y
  rw [applyGate_eq_mulVec_ket (Gate.t i).mat x y,Gate.mat]
  by_cases h : y=x
  · subst y; simp
  · simp [h,Ket]

/-- Compilation to Qatlib, in the original order. -/
def compile (w : List (Gate V)) : Circuit (Bits V) := w.map fun g => Step.gate g.mat

theorem compiled (w : List (Gate V)) :
    IsUnitaryCircuit (compile w) ∧ QueryCount (compile w) = 0 ∧ GateCount (compile w) = w.length := by
  induction w with
  | nil => simp [compile]
  | cons g w ih =>
    obtain ⟨hu,hq,hg⟩ := ih
    change IsUnitaryCircuit (Step.gate g.mat :: compile w) ∧ _
    simp only [compile,List.map_cons] at *
    simp [g.unitary,hu,hq,hg]

/-- The exact basis transformation, including multiplicity and global phase. -/
theorem basis (w : List (Gate V)) (x : Bits V) :
    Run 1 (compile w) (Ket x) = (ζ ^ (act w x).2) • Ket (act w x).1 := by
  induction w generalizing x with
  | nil => simp [compile,act]
  | cons g w ih =>
    change Run 1 (Step.gate g.mat :: compile w) _ = _
    rw [run_gate]
    cases g with
    | cx g =>
      rw [Gate.mat,applyGate_permMatrix_ket (cnot_involution g),ih]
      rfl
    | t i =>
      rw [t_ket,run_denote,ApplyGate,Matrix.mulVec_smul]
      change _ • ApplyGate _ _ = _
      rw [← run_denote,ih,smul_smul,← pow_add]
      rfl

/-- Entire circuit matrix, with no ignored scalar multiple. -/
def operator (w : List (Gate V)) := Denote 1 (compile w)

theorem operator_unitary (w : List (Gate V)) : operator w ∈ unitaryGroup (Bits V) ℂ :=
  denote_unitary _ (unitaryGroup _ ℂ).one_mem (compiled w).1

theorem entry (w : List (Gate V)) (x y : Bits V) :
    operator w y x = if y = (act w x).1 then ζ ^ (act w x).2 else 0 := by
  rw [operator,← applyGate_eq_mulVec_ket (Denote 1 (compile w)) x y,← run_denote,basis]
  simp [Ket]

/-- Phase polynomial followed by a reversible linear output. -/
def NormalForm (U : Matrix (Bits V) (Bits V) ℂ) (M : Matrix V V Bit)
    (fs : List (Bits V)) : Prop :=
  ∀ x y, U y x = if y = M *ᵥ x then ζ ^ exponent fs x else 0

theorem extract (w : List (Gate V)) :
    IsUnit (circuitParity (linear w)) ∧ (forms w).length = tcount w ∧
    (∀ f ∈ forms w, f ≠ 0) ∧ NormalForm (operator w) (circuitParity (linear w)) (forms w) := by
  refine ⟨parity_unit _,forms_length _,forms_nonzero _,fun x y => ?_⟩
  rw [entry,normal]

end QatlibQuantumCircuits.DepthOpt12.Phase
