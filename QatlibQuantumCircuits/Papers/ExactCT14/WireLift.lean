module

public import QatlibQuantumCircuits.Papers.ExactCT14.LocalGate

/-!
# Lifting a Boolean target wire

A wire is specified by reading and replacing its bit. Controls are constant on
the two-element fibres. The lifted matrix applies the same local map to both
amplitudes of each fibre, including when the other wires are entangled.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ExactCT14.CT

open Qatlib.Foundations.PureStateMath Matrix

/-- Laws for projecting and replacing one bit of a label. -/
structure Wire (I : Type*) where
  get : I → Bool
  set : I → Bool → I
  read_write : ∀ x b, get (set x b) = b
  write_read : ∀ x, set x (get x) = x
  overwrite : ∀ x a b, set (set x a) b = set x b

namespace Wire

variable {I : Type*} (w : Wire I) (M : I → Matrix Bool Bool ℂ)

/-- Amplitudes in a two-element fibre. -/
def slice (ψ : QState I) (x : I) : Vec := fun b => ψ (w.set x b)

variable [DecidableEq I]

/-- The lifted matrix has only two possible nonzero entries per row. -/
def lift : Matrix I I ℂ := Matrix.of fun x y =>
  ∑ b, M x (w.get x) b * (1 : Matrix I I ℂ) (w.set x b) y

theorem entry (x y : I) : w.lift M x y =
    if w.set x (w.get y) = y then M x (w.get x) (w.get y) else 0 := by
  rw [lift, Matrix.of_apply, Finset.sum_eq_single (w.get y)]
  · simp [one_apply]
  · intro b _ hb
    have hn : w.set x b ≠ y := by
      intro he
      apply hb
      rw [← he,w.read_write]
    simp [one_apply,hn]
  · simp

/-- Conjugate transpose acts inside the same fibre. -/
theorem adjoint (hm : ∀ x b, M (w.set x b) = M x) :
    (w.lift M)ᴴ = w.lift (fun x => (M x)ᴴ) := by
  ext x y
  rw [conjTranspose_apply, entry, entry]
  have iff : w.set y (w.get x) = x ↔ w.set x (w.get y) = y := by
    constructor
    · intro he
      conv_lhs => lhs; rw [← he]
      rw [w.overwrite,w.write_read]
    · intro he
      conv_lhs => lhs; rw [← he]
      rw [w.overwrite,w.write_read]
  by_cases h : w.set x (w.get y) = y
  · have e : M y = M x := by simpa only [h] using hm x (w.get y)
    rw [ite_eq_left (iff.mpr h),ite_eq_left h,conjTranspose_apply,e]
  · rw [ite_eq_right (mt iff.mp h),ite_eq_right h,star_zero]

variable [Fintype I]

/-- Qatlib's `ApplyGate` agrees with the local action at every output label. -/
theorem apply (ψ : QState I) (x : I) :
    ApplyGate (w.lift M) ψ x = ApplyGate (M x) (w.slice ψ x) (w.get x) := by
  simp only [ApplyGate,mulVec,dotProduct,lift,of_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simp [one_apply,ite_mul,slice]

theorem slice_apply (hm : ∀ x b, M (w.set x b) = M x) (ψ : QState I) (x : I) :
    w.slice (ApplyGate (w.lift M) ψ) x = ApplyGate (M x) (w.slice ψ x) := by
  funext b
  have hs : w.slice ψ (w.set x b) = w.slice ψ x := by
    funext c; simp only [slice, w.overwrite]
  change ApplyGate _ _ _ = _
  rw [w.apply,hm,w.read_write,hs]

/-- Fibrewise unitarity is enough for global unitarity of the lifted operator. -/
theorem unitary (hm : ∀ x b, M (w.set x b) = M x)
    (hu : ∀ x, M x ∈ unitaryGroup Bool ℂ) : w.lift M ∈ unitaryGroup I ℂ := by
  rw [mem_unitaryGroup_iff',star_eq_conjTranspose,w.adjoint M hm]
  apply Matrix.mulVec_injective
  funext ψ x
  rw [← mulVec_mulVec,one_mulVec]
  change ApplyGate _ (ApplyGate _ _) _ = _
  rw [w.apply,w.slice_apply M hm]
  have e := mem_unitaryGroup_iff'.mp (hu x)
  rw [star_eq_conjTranspose] at e
  rw [ApplyGate,ApplyGate,mulVec_mulVec,e,one_mulVec]
  exact congrArg ψ (w.write_read x)

end Wire

end QatlibQuantumCircuits.ExactCT14.CT
