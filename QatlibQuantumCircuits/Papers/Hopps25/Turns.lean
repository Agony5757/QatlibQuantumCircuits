module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import QatlibQuantumCircuits.Papers.Hopps25.Occurrences
public import QatlibQuantumCircuits.Papers.CnotHoles23.Physical

/-!
# From a phase polynomial to diagonal physical gates

Angles are in turns. A common phase per occurrence accounts for the
difference between the relative phase gate and the symmetric Z rotation.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.Hopps25

open BinaryCircuit CnotHoles23 Matrix

def cis (a : ℝ) : ℂ := Complex.exp (↑(2 * Real.pi * a) * Complex.I)

@[simp] theorem cis_zero : cis 0 = 1 := by simp [cis]

theorem cis_add (a b : ℝ) : cis (a+b) = cis a * cis b := by
  rw [cis,cis,cis,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

def rotate (δ θ : ℝ) : Local :=
  diagonal fun b => cis (δ + phaseBit θ b)

def rz (θ : ℝ) := rotate (-(θ/2)) θ

theorem rz_entries (θ : ℝ) : rz θ 0 0 = cis (-(θ/2)) ∧ rz θ 1 1 = cis (θ/2) ∧
    rz θ 0 1 = 0 ∧ rz θ 1 0 = 0 := by
  have he : -(θ/2) + θ = θ/2 := by ring
  simp [rz,rotate,phaseBit,he]

theorem rotate_unitary (δ θ : ℝ) : rotate δ θ ∈ unitaryGroup F ℂ := by
  rw [rotate,diagonal_mem_unitary,Pi.mem_unitary_iff]
  intro b
  rw [Unitary.mem_iff]
  have hu : ∀ a, ‖cis a‖ = 1 := fun a => Complex.norm_exp_ofReal_mul_I _
  simp [Complex.mul_conj,Complex.normSq_eq_norm_sq,mul_comm,hu]

variable {V : Type*} [DecidableEq V]

theorem rotate_action (i : V) (δ θ : ℝ) (ψ : Amplitudes V) (x : Bits V) :
    localAction i (rotate δ θ) ψ x = cis (δ + phaseBit θ (x i)) * ψ x := by
  simp [localAction,rotate,diagonal_apply]

end QatlibQuantumCircuits.Hopps25
