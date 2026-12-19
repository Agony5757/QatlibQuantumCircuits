module

public import QatlibQuantumCircuits.Papers.DepthOpt12.GlobalPhase
import Mathlib.Tactic.FinCases

/-!
# Distinct one-wire matrices need not give distinct tensor products

The four gates i^j X are distinct, act nontrivially on a bit and are closed
under inversion. Every word on three wires is a scalar phase times a mask
of bit flips. Even allowing all depths gives at most 4·8 matrices, below 4³.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.DepthOpt12.ScalarAlphabet

open Matrix Qatlib.Foundations.PureStateMath Complex Hardware
open scoped ComplexConjugate

/-- Four different one-wire X gates with fourth-root scalar factors. -/
def single (j : Fin 4) : Matrix Bool Bool ℂ := I^j.val • PauliX

private theorem i_four : I^4 = 1 := by rw [show 4=2*2 by decide,pow_mul,I_sq]; norm_num


theorem single_injective : Function.Injective single := by
  intro i j h
  have e := congrFun (congrFun h true) false
  simp [single,PauliX,permMatrix] at e
  have r := congrArg Complex.re e
  have s := congrArg Complex.im e
  fin_cases i <;> fin_cases j <;> first | rfl | (norm_num at r; done) | norm_num at s

theorem single_unitary (j : Fin 4) : single j ∈ unitaryGroup Bool ℂ := by
  have h := mem_unitaryGroup_iff.mp pauliX_unitary
  rw [star_eq_conjTranspose] at h
  have e : I * conj I = 1 := by rw [conj_I,mul_neg,← pow_two,I_sq,neg_neg]
  rw [mem_unitaryGroup_iff,star_eq_conjTranspose,single,conjTranspose_smul,Complex.star_def,
    Matrix.smul_mul, Matrix.mul_smul,h,smul_smul,map_pow,← mul_pow,e,one_pow,one_smul]

theorem single_inverse (j : Fin 4) : ∃ k, (single j)ᴴ = single k := by
  have e : PauliXᴴ = PauliX := permMatrix_conjTranspose (by intro b; simp)
  unfold single
  rw [conjTranspose_smul,e,Complex.star_def]
  fin_cases j
  · exact ⟨0,by simp⟩
  · exact ⟨3,by simp⟩
  · exact ⟨2,by simp [I_sq]⟩
  · exact ⟨1,by simp⟩

abbrev Label := Register (Fin 3)
abbrev Letter := Fin 3 × Fin 4

/-- Arbitrary instruction sequences, including all disjoint layers. -/
def action (w : List Letter) : Matrix Label Label ℂ :=
  (w.map fun g => onWire g.1 (single g.2)).prod

def mask (z x : Label) : Label := fun i => x i ^^ z i

def code (p : Fin 4 × Label) : Matrix Label Label ℂ := I^p.1.val • permMatrix (mask p.2)

private theorem gate_at (i : Fin 3) (j : Fin 4) (ψ : QState Label) (x : Label) :
    ApplyGate (onWire i (single j)) ψ x =
      I^j.val * ψ (Function.update x i (!x i)) := by
  change ApplyGate ((target i).lift (fun _ => single j)) _ _ = _
  rw [ExactCT14.CT.Wire.apply,single,ApplyGate,Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul]
  exact congrArg (I^j.val * ·)
    (applyGate_permMatrix (σ:=Bool.not) (by intro b; simp) _ _)

private theorem encoded (w : List Letter) :
    ∃ (k : ℕ) (z : Label), ∀ ψ x, ApplyGate (action w) ψ x = I^k * ψ (mask z x) := by
  induction w with
  | nil =>
    refine ⟨0,fun _ => false,fun ψ x => ?_⟩
    have e : mask (fun _ => false) x = x := by funext i; simp [mask]
    simp [action,e,ApplyGate]
  | cons g w ih =>
    obtain ⟨k,z,h⟩ := ih
    refine ⟨g.2.val+k,Function.update z g.1 (!z g.1),fun ψ x => ?_⟩
    change ApplyGate (onWire g.1 (single g.2) * action w) _ _ = _
    rw [applyGate_mul,gate_at,h,pow_add,mul_assoc]
    have he : mask z (Function.update x g.1 (!x g.1)) =
        mask (Function.update z g.1 (!z g.1)) x := by
      funext i
      by_cases hi : i = g.1
      · subst i; simp [mask]
      · simp [mask,hi]
    rw [he]

theorem in_codes (w : List Letter) : action w ∈ Set.range code := by
  obtain ⟨k,z,h⟩ := encoded w
  refine ⟨(⟨k%4,by omega⟩,z),?_⟩
  apply Matrix.mulVec_injective
  funext ψ x
  have he : I^k = I^(k%4) := by
    conv_lhs => rw [← Nat.div_add_mod k 4,pow_add,pow_mul,i_four,one_pow,one_mul]
  have hv : Function.Involutive (mask z) := by intro y; funext i; simp [mask]
  change ApplyGate (code _) ψ x = ApplyGate _ _ _
  rw [h,he,code,ApplyGate,Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul]
  exact congrArg (I^(k%4) * ·) (applyGate_permMatrix hv ψ x)

/-- With k = 4 and n = 3, even all products of these gates give strictly
fewer than k^n possible transformations. -/
theorem layer_lower_fails : (Set.range action).ncard ≤ 32 ∧ 32 < 4^3 := by
  classical
  have he : Set.range action ⊆ Set.range code := by rintro _ ⟨w,rfl⟩; exact in_codes w
  refine ⟨(Set.ncard_le_ncard he).trans ?_,by decide⟩
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  simpa [Label,Register] using Fintype.card_range_le code

end QatlibQuantumCircuits.DepthOpt12.ScalarAlphabet
