module

public import QatlibQuantumCircuits.Papers.DepthOpt12.BlockDeterminant

/-!
# Determinant restrictions for two, three and four wires

These apply to arbitrary words and arbitrary scheduling. They concern the
whole register and therefore must not be imposed on clean columns alone.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.DepthOpt12.Hardware

open Matrix ExactCT14 ExactCT14.CT Complex Qatlib.Foundations.PureStateMath
open scoped ComplexConjugate

variable {W : Type} [DecidableEq W] [Fintype W]

theorem primitive_det (i : W) (g : Op (Rest i)) :
    (gate (W:=W) ⟨i,g⟩).val.det =
      let d := 2^(Fintype.card W - 1)
      match g with
      | .h => (-1)^d
      | .p => I^d
      | .pd => conj I^d
      | .t => ζ^d
      | .td => conj ζ^d
      | .cx _ => (-1)^(2^(Fintype.card W - 2)) := by
  cases g with
  | h => exact one_site_det i .h _ (fun _ => det_h)
  | p => exact one_site_det i .p _ (fun _ => det_p)
  | t => exact one_site_det i .t _ (fun _ => det_t)
  | pd => exact one_site_det i .pd _ (fun _ => by rw [Op.mat,det_conjTranspose,det_p]; rfl)
  | td => exact one_site_det i .td _ (fun _ => by rw [Op.mat,det_conjTranspose,det_t]; rfl)
  | cx j => exact cx_det i j

theorem det_power (w : List (Instr W)) (k : ℕ)
    (h : ∀ g ∈ w, (gate g).val.det ^ k = 1) : (value w).val.det ^ k = 1 := by
  induction w with
  | nil => simp
  | cons g w ih =>
    rw [product_cons]
    change ((gate g).val * (value w).val).det^k = _
    rw [det_mul,mul_pow,h g List.mem_cons_self,
      ih (fun a ha => h a (List.mem_cons_of_mem g ha)),mul_one]

private theorem i_four : I^4 = 1 := by rw [show 4=2*2 from rfl,pow_mul,I_sq]; norm_num
private theorem i_eight : I^8 = 1 := by rw [show 8=4*2 from rfl,pow_mul,i_four,one_pow]

private theorem ni_eight : (-I)^8 = 1 := by rw [show 8=2*4 from rfl,pow_mul,neg_sq,I_sq]; norm_num

theorem two_clifford (w : List (Instr (Fin 2))) (h : FreeWord w) :
    (value w).val.det^2 = 1 := by
  apply det_power
  rintro ⟨i,g⟩ hg
  have e := h _ hg
  rw [primitive_det]
  cases g <;> simp only [paid,Fintype.card_fin] at e ⊢
  all_goals first | contradiction | norm_num [← pow_mul,← map_pow,i_four]

theorem two_det (w : List (Instr (Fin 2))) : (value w).val.det^4 = 1 := by
  apply det_power
  rintro ⟨i,g⟩ _
  rw [primitive_det]
  cases g <;> norm_num [← pow_mul,← map_pow,i_eight,phase_eight]

theorem three_det (w : List (Instr (Fin 3))) : (value w).val.det^2 = 1 := by
  apply det_power
  rintro ⟨i,g⟩ _
  rw [primitive_det]
  cases g <;> norm_num [← pow_mul,← map_pow,i_eight,ni_eight,phase_eight]

theorem four_det (w : List (Instr (Fin 4))) : (value w).val.det = 1 := by
  rw [← pow_one (value w).val.det]
  apply det_power
  rintro ⟨i,g⟩ _
  rw [primitive_det]
  cases g <;> norm_num [← map_pow,i_eight,ni_eight,phase_eight]

variable {I : Type} [DecidableEq I] [Fintype I]

theorem perm_det (p : Equiv.Perm I) : (permMatrix p).det = ((Equiv.Perm.sign p : ℤ) : ℂ) := by
  have h : permMatrix p = (1 : Matrix I I ℂ).submatrix id p := by
    ext i j
    simp [permMatrix,one_apply]
  rw [h,det_permute',det_one,mul_one]

end QatlibQuantumCircuits.DepthOpt12.Hardware
