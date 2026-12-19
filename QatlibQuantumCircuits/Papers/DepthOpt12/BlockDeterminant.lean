module

public import QatlibQuantumCircuits.Papers.DepthOpt12.PhaseRange
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Determinants on a whole register

Split off the physical target. The remaining assignments index independent
two-dimensional blocks. A control splits those assignments into two halves.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.DepthOpt12.Hardware

open Matrix Qatlib.Foundations.PureStateMath ExactCT14 ExactCT14.CT Complex
open scoped ComplexConjugate

theorem det_bool (M : Matrix Bool Bool ℂ) :
    M.det = M false false * M true true - M false true * M true false := by
  rw [← det_submatrix_equiv_self finTwoEquiv M,det_fin_two]
  rfl

theorem det_h : Hadamard.det = -1 := by
  rw [det_bool]
  change rTwo⁻¹ * 1 * (rTwo⁻¹ * (-1)) - rTwo⁻¹ * 1 * (rTwo⁻¹ * 1) = -1
  rw [mul_one]
  rw [← mul_assoc,← pow_two,inv_pow,rTwo_sq]
  norm_num

theorem det_t : T.det = ζ := by
  rw [det_bool]
  simp [T,Elem.mat,Elem.act,one_apply]

theorem det_p : S.det = I := by rw [S,det_mul,det_t,← pow_two,phase_sq]

theorem det_conditional (c : Bool) : (controlledX c).det = if c then -1 else 1 := by
  cases c
  · simp [controlledX]
  · rw [det_bool]
    simp [controlledX,PauliX,permMatrix]

variable {W : Type} [DecidableEq W]

abbrev Rest (i : W) := {j : W // j ≠ i}

theorem rest_eq (i : W) (x y : Register W) :
    Function.update x i (y i) = y ↔ (fun j : Rest i => x j.val) = (fun j => y j.val) := by
  constructor
  · intro h
    funext j
    simpa only [Function.update_of_ne j.property] using congrFun h j.val
  · intro h
    funext j
    by_cases e : j=i
    · rw [e,Function.update_self]
    · rw [Function.update_of_ne e]
      exact congrFun h ⟨j,e⟩

variable [Fintype W]

theorem rest_size (i : W) : Fintype.card (Rest i) = Fintype.card W - 1 := by
  change Fintype.card {j : W // ¬ j=i} = _
  rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]

theorem target_blocks (i : W) (M : Register (Rest i) → Matrix Bool Bool ℂ) :
    ((target i).lift (fun x => M (fun j => x j.val))).det = ∏ y, (M y).det := by
  let e := Equiv.piSplitAt i (fun _ => Bool)
  have he : (target i).lift (fun x => M (fun j => x j.val)) =
      (blockDiagonal M).submatrix e e := by
    ext x y
    rw [Wire.entry,submatrix_apply,blockDiagonal_apply]
    exact if_congr (rest_eq i x y) rfl rfl
  rw [he,det_submatrix_equiv_self,det_blockDiagonal]

theorem gate_blocks (i : W) (g : Op (Rest i)) :
    (gate (W:=W) ⟨i,g⟩).val.det = ∏ x : Register (Rest i), (g.mat x).det :=
  target_blocks i (fun x => g.mat x)

theorem one_site_det (i : W) (g : Op (Rest i)) (z : ℂ) (h : ∀ x, (g.mat x).det = z) :
    (gate (W:=W) ⟨i,g⟩).val.det = z^(2^(Fintype.card W-1)) := by
  rw [gate_blocks]
  simp only [h,Finset.prod_const,Finset.card_univ,Register,Fintype.card_fun,
    Fintype.card_bool,rest_size]

theorem split_product (j : W) (f : Bool → ℂ) :
    (∏ x : Register W, f (x j)) = (f true * f false)^(2^(Fintype.card W-1)) := by
  rw [Fintype.prod_equiv (Equiv.piSplitAt j (fun _ => Bool)) _ (fun p => f p.1) (by intro; rfl),
    Fintype.prod_prod_type_right]
  simp only [Fintype.prod_bool,Finset.prod_const,Finset.card_univ,Fintype.card_fun,
    Fintype.card_bool,rest_size]

theorem cx_det (i : W) (j : Rest i) :
    (gate (W:=W) ⟨i,.cx j⟩).val.det = (-1)^(2^(Fintype.card W-2)) := by
  rw [gate_blocks]
  simp only [Op.mat,det_conditional]
  rw [split_product j (fun c => if c then (-1:ℂ) else 1),rest_size,Nat.sub_sub]
  simp

end QatlibQuantumCircuits.DepthOpt12.Hardware
