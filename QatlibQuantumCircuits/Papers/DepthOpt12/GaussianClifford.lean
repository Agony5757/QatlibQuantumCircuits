module

public import QatlibQuantumCircuits.Papers.DepthOpt12.Gaussian

/-!
# Distinguishing zero and one T stage

Clifford words have a common Gaussian scale. In a nonempty parallel T
layer the zero input has phase one, and a one-hot vector at a target has
phase ω. Clifford factors on either side cannot remove this obstruction.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.DepthOpt12.Hardware

open Matrix Complex Qatlib.Foundations.PureStateMath ExactCT14 ExactCT14.CT

variable {W : Type} [DecidableEq W] [Fintype W]

theorem gaussian_gate (g : Instr W) (z : ℂ) (hz : z ≠ 0)
    (h : ∀ x b c, z * localMat g x b c ∈ integralI) : Gaussian (gate g).val := by
  refine ⟨z,hz,fun x y => ?_⟩
  change z * ((target g.1).lift (localMat g)) x y ∈ integralI
  rw [Wire.entry]
  split
  · exact h _ _ _
  · rw [mul_zero]; exact integralI.zero_mem

theorem clifford_letter (g : Instr W) (h : paid g = false) : Gaussian (gate g).val := by
  obtain ⟨i,g⟩ := g
  cases g with
  | h =>
    apply gaussian_gate _ rTwo rTwo_ne
    intro x b c
    change rTwo * (rTwo⁻¹ * (if b && c then (-1 : ℂ) else 1)) ∈ _
    rw [mul_inv_cancel_left₀ rTwo_ne]
    split
    · exact integralI.neg_mem integralI.one_mem
    · exact integralI.one_mem
  | t | td => contradiction
  | p | pd =>
    apply gaussian_gate _ 1 one_ne_zero
    intro x b c
    cases b <;> cases c <;> simp [localMat,Op.mat,phase_diagonal,i_integral]
  | cx j =>
    apply gaussian_gate _ 1 one_ne_zero
    intro x b c
    cases b <;> cases c <;> cases h' : x j.val <;>
      simp [localMat,Op.mat,controlledX,PauliX,permMatrix,h']

theorem gaussian_clifford {U : Space W} (hu : U ∈ clifford W) : Gaussian U.val := by
  obtain ⟨w,hw,rfl⟩ := hu
  induction w with
  | nil => exact Gaussian.one
  | cons g w ih =>
    exact (clifford_letter g (hw g List.mem_cons_self)).mul
      (ih (fun a h => hw a (List.mem_cons_of_mem g h)))

theorem positive_head (g : Instr W) (hg : g.2 = .t) (w : List (Instr W))
    (x : Register W) (ψ : QState (Register W)) :
    ApplyGate (value (g::w)).val ψ x =
      (if x g.1 then ζ else 1) * ApplyGate (value w).val ψ x := by
  rw [product_cons]
  change ApplyGate ((gate g).val * (value w).val) _ _ = _
  rw [applyGate_mul,gate_at,localMat,hg,Op.mat]
  change ApplyGate T (fun b => ApplyGate (value w).val ψ (Function.update x g.1 b)) (x g.1) = _
  rw [t_apply,ph,Function.update_eq_self]
  cases x g.1 <;> simp

theorem positive_zeros {w : List (Instr W)} (h : ∀ g ∈ w, g.2 = .t)
    (x : Register W) (hx : ∀ g ∈ w, x g.1 = false) (ψ : QState (Register W)) :
    ApplyGate (value w).val ψ x = ψ x := by
  induction w with
  | nil => simp [ApplyGate]
  | cons g w ih =>
    rw [positive_head _ (h _ List.mem_cons_self),hx _ List.mem_cons_self]
    simpa using ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
      (fun a ha => hx a (List.mem_cons_of_mem _ ha))

theorem positive_not_gaussian {U : Space W} (hu : U ∈ positives W) : ¬Gaussian U.val := by
  obtain ⟨w,hw,h,rfl⟩ := hu
  intro he
  let z : Register W := fun _ => false
  have hz : (value w).val z z = 1 := by
    rw [← applyGate_eq_mulVec_ket (value w).val z z,positive_zeros h z (by intros; rfl),ket_self]
  cases w with
  | nil => exact hw.1 rfl
  | cons g w =>
    let x : Register W := fun i => decide (i=g.1)
    have hx (a : Instr W) (ha : a ∈ w) : x a.1 = false := by
      have e : a.1 ≠ g.1 := by
        intro heq
        apply Finset.disjoint_left.mp ((List.pairwise_cons.mp hw.2).1 a ha) (target_mem g)
        rw [← heq]; exact target_mem _
      simp [x,e]
    apply he.no_phase (k:=x) (l:=x) hz
    rw [← applyGate_eq_mulVec_ket (value (g::w)).val x x,positive_head g (h _ List.mem_cons_self),
      positive_zeros (fun a ha => h a (List.mem_cons_of_mem _ ha)) x hx,ket_self]
    simp [x]

theorem one_stage_not_gaussian {U : Space W}
    (h : U ∈ TLevels.level (clifford W) (positives W) 1) : ¬Gaussian U.val := by
  obtain ⟨c,hc,t,ht,v,hv,rfl⟩ := h
  intro h
  have g := (gaussian_clifford ((clifford W).inv_mem hc)).mul
    (h.mul (gaussian_clifford ((clifford W).inv_mem hv)))
  change Gaussian (c⁻¹ * (c*t*v*v⁻¹)).val at g
  rw [mul_inv_cancel_right,inv_mul_cancel_left] at g
  exact positive_not_gaussian ht g

end QatlibQuantumCircuits.DepthOpt12.Hardware
