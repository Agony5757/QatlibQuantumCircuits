module

public import QatlibQuantumCircuits.Papers.DepthOpt12.GaussianClifford
public import QatlibQuantumCircuits.Papers.DepthOpt12.WordDeterminant
public import QatlibQuantumCircuits.Papers.DepthOpt12.PauliAndRoot
import Mathlib.Tactic.FinCases

/-!
# Obstructions for two-wire control gates

Both controlled-P and controlled-√X have Gaussian entries after scaling but
determinant i. A controlled-T or controlled-fourth-root of X has determinant
ω and needs additional width even at arbitrarily large depth.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.DepthOpt12.Figures

open Hardware Qatlib.Foundations.PureStateMath ExactCT14 ExactCT14.CT Matrix Complex
open scoped ComplexConjugate

def swapPair : Reg 2 ≃ Bool × Bool where
  toFun x := (x 1,x 0)
  invFun x := ![x.2,x.1]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv x := rfl

theorem control_det (M : Matrix Bool Bool ℂ) : (control M).det = M.det := by
  let B (b : Bool) := if b then M else 1
  have e : control M = (blockDiagonal B).submatrix swapPair swapPair := by
    ext y x
    rw [control,of_apply,submatrix_apply,blockDiagonal_apply]
    change _ = if y 0=x 0 then B (y 0) (y 1) (x 1) else 0
    split
    · rename_i h; rw [h]
    · rfl
  rw [e,det_submatrix_equiv_self,det_blockDiagonal,Fintype.prod_bool]
  simp [B]

theorem control_phase {M : Matrix Bool Bool ℂ} {w : List (Instr (Fin 2))} {z : ℂ}
    (hz : conj z * z = 1) (h : (value w).val = z • control M) : z^8 = 1 := by
  let x : Reg 2 := ![false,false]
  have hd := entry_dyadic w x x
  rw [h,Matrix.smul_apply,smul_eq_mul] at hd
  exact scalar_period (by simpa [x,control] using hd) hz

theorem control_clifford_det {M : Matrix Bool Bool ℂ} {U : Space (Fin 2)}
    (hu : U ∈ clifford (Fin 2)) (he : PhaseEquivalent (control M) U.val) : M.det^2 = 1 := by
  obtain ⟨w,hw,rfl⟩ := hu
  obtain ⟨z,hz,h⟩ := he
  have f := two_clifford w hw
  rw [h,det_smul,show Fintype.card (Reg 2) = 4 by simp [Reg],control_det,mul_pow,
    ← pow_mul,control_phase hz h,one_mul] at f
  exact f

theorem control_word_det {M : Matrix Bool Bool ℂ} (w : List (Instr (Fin 2)))
    (he : PhaseEquivalent (control M) (value w).val) : M.det^4 = 1 := by
  obtain ⟨z,hz,h⟩ := he
  have f := two_det w
  rw [h,det_smul,show Fintype.card (Reg 2) = 4 by simp [Reg],control_det,mul_pow,
    ← pow_mul,show 4*4=8*2 from rfl,pow_mul,control_phase hz h,one_pow,one_mul] at f
  exact f

theorem no_control_t (w : List (Instr (Fin 2))) :
    ¬PhaseEquivalent (control T) (value w).val := by
  intro h
  have e := control_word_det w h
  rw [det_t,phase_four] at e
  norm_num at e

/-- The fourth root of X whose two eigenvalues are 1 and ω. -/
def fourthRoot : Matrix Bool Bool ℂ := Hadamard * T * Hadamard

theorem fourthRoot_sq : fourthRoot * fourthRoot = rootX := by
  have h : Hadamard * Hadamard = 1 := by
    have e := mem_unitaryGroup_iff.mp hadamard_unitary
    rw [star_eq_conjTranspose,hadamard_conjTranspose] at e
    exact e
  rw [fourthRoot,Matrix.mul_assoc,← Matrix.mul_assoc Hadamard,← Matrix.mul_assoc Hadamard,
    h,one_mul,Matrix.mul_assoc,← Matrix.mul_assoc T,show T * T = S from rfl]
  ext i j
  cases i <;> cases j <;>
    simp [phase_diagonal,mul_apply,Hadamard,rootX]
  all_goals
    rw [mul_left_comm _ I,← pow_two,inv_pow,show (Complex.ofReal (Real.sqrt 2))^2 = 2 from rTwo_sq]
    ring

theorem no_control_fourth (w : List (Instr (Fin 2))) :
    ¬PhaseEquivalent (control fourthRoot) (value w).val := by
  intro h
  have e := control_word_det w h
  rw [fourthRoot,det_mul,det_mul,det_h,det_t,neg_one_mul,mul_neg_one,neg_neg,phase_four] at e
  norm_num at e

theorem rootX_det : rootX.det = I := by
  rw [det_bool]
  simp [rootX]
  ring

theorem gaussian_control (M : Matrix Bool Bool ℂ) (z : ℂ) (hz : z ≠ 0) (hi : z ∈ integralI)
    (hm : ∀ a b, z*M a b ∈ integralI) : Gaussian (control M) := by
  refine ⟨z,hz,fun x y => ?_⟩
  rw [control,of_apply]
  split
  · split
    · exact hm _ _
    · rw [one_apply]
      split <;> simp [hi]
  · simp

theorem gaussian_p : Gaussian (control S) := by
  apply gaussian_control _ 1 one_ne_zero integralI.one_mem
  intro a b
  cases a <;> cases b <;> simp [phase_diagonal,i_integral]

theorem gaussian_root : Gaussian (control rootX) := by
  apply gaussian_control _ 2 (by norm_num) (by norm_num)
  intro a b
  rw [rootX,of_apply,mul_div_cancel₀ _ (by norm_num : (2:ℂ) ≠ 0)]
  exact integralI.add_mem integralI.one_mem (by split; exact i_integral;exact integralI.neg_mem i_integral)

end QatlibQuantumCircuits.DepthOpt12.Figures
