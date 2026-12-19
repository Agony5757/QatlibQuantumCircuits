module

public import QatlibQuantumCircuits.Papers.DepthOpt12.GlobalPhase

/-!
# Phase orbits and exact depth

The one-parameter correction in §4 produces a nonidentity phase multiple of
the identity on any nonempty register. It is exactly realizable, but never
at the empty depth. The symbolic reference key need not be a unitary either.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.DepthOpt12.Hardware

open Matrix Qatlib.Foundations.PureStateMath ExactCT14
open scoped ComplexConjugate

variable {W : Type*} [DecidableEq W] [Fintype W]

/-- Every primitive word realizes a product of singleton valid layers. -/
theorem singleton_schedule (w : List (Instr W)) :
    value w ∈ depthSet (allowed (device W).catalogue) w.length := by
  refine ⟨w.map gate,List.length_map _,?_,rfl⟩
  intro g hg
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hg
  apply ((device W).catalogue_ok _).mpr
  exact ⟨[a],by simp [Device.Layer],by change gate a * 1 = _;rw [mul_one]⟩

/-- Both phase-equivalent targets are realizable, yet they disagree on
existence at depth zero, where the identity is already optimal. -/
theorem exact_depth_gap (i : W) :
    let L := allowed (device W).catalogue
    let V := value (correction i)
    PhaseEquivalent (1 : Matrix (Register W) (Register W) ℂ) V.val ∧
    (1 : Space W) ∈ depthSet L 0 ∧ V ∈ depthSet L 6 ∧ V ∉ depthSet L 0 := by
  intro L V
  have hs : PhaseEquivalent (1 : Matrix (Register W) (Register W) ℂ) V.val := by
    refine ⟨conj ζ,?_,correction_eq i⟩
    rw [starRingEnd_self_apply,mul_comm,phase_norm]
  refine ⟨hs,⟨[],rfl,by simp,rfl⟩,singleton_schedule (correction i),?_⟩
  rintro ⟨w,hw,_,he⟩
  have he' : (1 : Space W) = V := by rw [List.length_eq_zero_iff.mp hw] at he; exact he
  let x : Register W := fun _ => false
  have h := congrFun (congrFun (congrArg Subtype.val he') x) x
  change (1 : Matrix (Register W) (Register W) ℂ) x x = (value (correction i)).val x x at h
  rw [correction_eq,Matrix.smul_apply,smul_eq_mul,one_apply_eq,mul_one] at h
  have g := congrArg (starRingEnd ℂ) h
  rw [map_one,starRingEnd_self_apply] at g
  have bad := phase_four
  rw [← g] at bad
  norm_num at bad

/-- The scaled reference key of a Hadamard is not a physical unitary. -/
theorem hadamard_key_not_unitary :
    let ps := [(false,false),(false,true),(true,false),(true,true)]
    phaseKey ps Hadamard ∉ unitaryGroup Bool ℂ := by
  intro ps
  have h0 : reference Hadamard ps = rTwo⁻¹ := by
    have hh : Hadamard false false = rTwo⁻¹ := hadamard_apply_false _
    rw [show ps = _ :: _ from rfl,reference,hh,ite_eq_right (inv_ne_zero rTwo_ne)]
  intro hu
  have h := mem_unitaryGroup_iff.mp hu
  rw [star_eq_conjTranspose,phaseKey,h0,map_inv₀,conj_rTwo,conjTranspose_smul,
    Complex.star_def,map_inv₀,conj_rTwo,hadamard_conjTranspose,Matrix.smul_mul,
    Matrix.mul_smul,hadamard_mul_self,smul_smul,← pow_two,inv_pow,rTwo_sq] at h
  have e := congrFun (congrFun h true) true
  norm_num at e

end QatlibQuantumCircuits.DepthOpt12.Hardware
