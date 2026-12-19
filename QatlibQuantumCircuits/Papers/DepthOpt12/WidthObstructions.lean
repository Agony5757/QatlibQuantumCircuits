module

public import QatlibQuantumCircuits.Papers.DepthOpt12.FourierEight

/-!
# Two unrestricted depth exclusions in §6.1

The three-wire quantum Fourier transform and the four-wire controlled
Toffoli fail whole-register determinant constraints at every depth, even
up to a global phase. The width restriction is essential.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.DepthOpt12.Hardware

open ExactCT14 Qatlib.Foundations.PureStateMath Matrix
open scoped ComplexConjugate

/-- A numbering is arbitrary provided it is the same on both axes. -/
def qft (e : Reg 3 ≃ Fin 8) : Matrix (Reg 3) (Reg 3) ℂ :=
  Fourier.eight.submatrix e e

theorem no_qft (e : Reg 3 ≃ Fin 8) (w : List (Instr (Fin 3))) :
    ¬ PhaseEquivalent (qft e) (value w).val := by
  rintro ⟨z,hz,h⟩
  have hd : Dyadic z := by
    have he := entry_dyadic w (e.symm 0) (e.symm 0)
    rw [h,Matrix.smul_apply,smul_eq_mul,qft,submatrix_apply,e.apply_symm_apply,
      Fourier.eight,of_apply,Fin.val_zero,Nat.zero_mul,pow_zero] at he
    have hm := dyadic_product he (dyadic_integral (cyclo.pow_mem rTwo_mem 3))
    rwa [mul_assoc,one_div,inv_mul_cancel₀ (pow_ne_zero _ rTwo_ne),mul_one] at hm
  have hd3 : Fintype.card (Reg 3) = 8 := by simp [Reg]
  have f := three_det w
  rw [h,det_smul,hd3,scalar_period hd hz,one_mul,qft,det_submatrix_equiv_self,
    Fourier.det_squared] at f
  norm_num at f

theorem no_inverse_qft (e : Reg 3 ≃ Fin 8) (w : List (Instr (Fin 3))) :
    ¬ PhaseEquivalent (qft e)ᴴ (value w).val := by
  rintro ⟨z,hz,h⟩
  apply no_qft e (dagger w)
  refine ⟨conj z,by rw [starRingEnd_self_apply,mul_comm,hz],?_⟩
  rw [dagger_value]
  change (value w).valᴴ = _
  rw [h,conjTranspose_smul,conjTranspose_conjTranspose]
  rfl

theorem no_transposition (x y : Reg 4) (h : x ≠ y) (w : List (Instr (Fin 4))) :
    ¬ PhaseEquivalent (permMatrix (Equiv.swap x y)) (value w).val := by
  rintro ⟨z,hz,he⟩
  have hd := entry_dyadic w y x
  rw [he,Matrix.smul_apply,smul_eq_mul] at hd
  have hd' : Dyadic z := by simpa [permMatrix] using hd
  have h4 : Fintype.card (Reg 4) = 16 := by simp [Reg]
  have f := four_det w
  rw [he,det_smul,h4,show 16=8*2 from rfl,pow_mul,scalar_period hd' hz,one_pow,one_mul,
    perm_det,Equiv.Perm.sign_swap h] at f
  norm_num at f

def threeControls (x : Reg 4) := Function.update x 3 (x 3 ^^ (x 0 && x 1 && x 2))

theorem single_swap : threeControls =
    (Equiv.swap ![true,true,true,false] ![true,true,true,true] : Equiv.Perm (Reg 4)) := by
  funext x
  exact of_decide_eq_true ((Check.allBits_iff 4
    (fun u => decide (threeControls u =
      (Equiv.swap ![true,true,true,false] ![true,true,true,true] : Equiv.Perm (Reg 4)) u))).mp
    (by decide +kernel) x)

theorem no_controlled_toffoli (w : List (Instr (Fin 4))) :
    ¬ PhaseEquivalent (permMatrix threeControls) (value w).val := by
  rw [single_swap]
  exact no_transposition _ _ (by decide +kernel) w

end QatlibQuantumCircuits.DepthOpt12.Hardware
