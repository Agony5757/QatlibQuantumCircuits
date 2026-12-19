module

public import QatlibQuantumCircuits.Papers.DepthOpt12.Relabel
public import QatlibQuantumCircuits.Papers.DepthOpt12.PhaseKey
public import QatlibQuantumCircuits.Papers.DepthOpt12.OddCap

/-!
# What must be expanded in quotient search

An exact target is preserved by a collision test using all images under
the depth-preserving symmetries. Permitting phases gives a phase-equivalent
product. A single representative of the prefix is insufficient in general.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.DepthOpt12

open Matrix
open scoped ComplexConjugate

variable {I : Type*} [DecidableEq I] [Fintype I]

/-- The relation on unitaries ignoring a scalar phase only. -/
def SamePhase (A B : unitaryGroup I ℂ) := PhaseEquivalent A.val B.val

theorem SamePhase.refl (A : unitaryGroup I ℂ) : SamePhase A A :=
  ⟨1,by simp,by simp⟩

theorem SamePhase.mul {A B C D : unitaryGroup I ℂ} (h : SamePhase A B) (k : SamePhase C D) :
    SamePhase (A*C) (B*D) := by
  obtain ⟨z,hz,e⟩ := h
  obtain ⟨w,hw,f⟩ := k
  refine ⟨z*w,?_,?_⟩
  · rw [map_mul,mul_mul_mul_comm,hz,hw,one_mul]
  · change B.val * D.val = (z*w) • (A.val * C.val)
    rw [e,f,Matrix.smul_mul,Matrix.mul_smul,smul_smul]

theorem SamePhase.trans {A B C : unitaryGroup I ℂ} (h : SamePhase A B) (g : SamePhase B C) :
    SamePhase A C := by
  obtain ⟨z,hz,e⟩ := h
  obtain ⟨w,hw,f⟩ := g
  exact ⟨w*z,by rw [map_mul,mul_mul_mul_comm,hw,hz,one_mul],by rw [f,e,smul_smul]⟩

/-- The expanded prefix and candidate suffix tests both use this relation. -/
def Uses {X : Type*} (R : X → X → Prop) (P S : Set X) :=
  P ⊆ S ∧ ∀ x ∈ S, ∃ p ∈ P, R p x

namespace Hardware

variable {W : Type*} [Fintype W] [DecidableEq W]

def Image (p x : Space W) := ∃ σ : Equiv.Perm W, x = relabel σ p ∨ x = relabel σ p⁻¹

def Orbit (p x : Space W) := ∃ v, Image p v ∧ SamePhase v x

/-- Exact depth is preserved after expanding an image. -/
theorem image_mem {p x : Space W} {d : ℕ} (hp : p ∈ depthSet (allowed (device W).catalogue) d)
    (h : Image p x) : x ∈ depthSet (allowed (device W).catalogue) d := by
  obtain ⟨σ,rfl|rfl⟩ := h
  · exact (symmetry_depth σ d p).1.mpr hp
  · exact (symmetry_depth σ d p⁻¹).1.mpr ((symmetry_depth σ d p).2.mpr hp)

/-- Exact reconstruction using the two symmetries that preserve depth. -/
theorem image_meet (d e : ℕ) (U : Space W) {P Q : Set (Space W)}
    (hp : Uses Image P (depthSet (allowed (device W).catalogue) d))
    (hq : Uses Image Q (depthSet (allowed (device W).catalogue) e)) :
    U ∈ depthSet (allowed (device W).catalogue) (d+e) ↔
    ∃ p ∈ P, ∃ q ∈ Q, ∃ x, Image p x ∧ Image q (x⁻¹ * U) := by
  rw [split_iff]
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    obtain ⟨p,pp,pe⟩ := hp.2 x hx
    obtain ⟨q,qq,qe⟩ := hq.2 _ hy
    exact ⟨p,pp,q,qq,x,pe,qe⟩
  · rintro ⟨p,pp,q,qq,x,px,qx⟩
    exact ⟨x,image_mem (hp.1 pp) px,_,image_mem (hq.1 qq) qx,rfl⟩

/-- Including phases is complete for the quotient problem. The target
guarantee is stated with the scalar explicitly retained. -/
theorem orbit_meet (d e : ℕ) (U : Space W) {P Q : Set (Space W)}
    (hp : Uses Orbit P (depthSet (allowed (device W).catalogue) d))
    (hq : Uses Orbit Q (depthSet (allowed (device W).catalogue) e)) :
    (∃ V ∈ depthSet (allowed (device W).catalogue) (d+e), SamePhase V U) ↔
    ∃ p ∈ P, ∃ q ∈ Q, ∃ x, Orbit p x ∧ Orbit q (x⁻¹ * U) := by
  constructor
  · rintro ⟨V,hv,hvu⟩
    obtain ⟨x,hx,y,hy,rfl⟩ := (split_iff _ d e _).mp hv
    obtain ⟨p,pp,pe⟩ := hp.2 x hx
    obtain ⟨q,qq,z,he,hz⟩ := hq.2 _ hy
    exact ⟨p,pp,q,qq,x,pe,z,he,hz.trans ((SamePhase.refl x⁻¹).mul hvu)⟩
  · rintro ⟨p,pp,q,qq,x,⟨y,py,hy⟩,z,qz,hz⟩
    have h := hy.mul hz
    rw [mul_inv_cancel_left] at h
    exact ⟨y*z,(split_iff _ d e _).mpr
      ⟨y,image_mem (hp.1 pp) py,z,image_mem (hq.1 qq) qz,inv_mul_cancel_left _ _⟩,h⟩

end Hardware

/-- Take an S† prefix with representative S and an empty suffix. The correct
prefix matches, while the inverse representative misses. The class of the
prefix times the target even contains Z, outside the identity class. -/
theorem one_representative_misses :
    let U := sLayer⁻¹
    U⁻¹ * U = 1 ∧ ¬ SamePhase 1 (sLayer⁻¹ * U) := by
  intro U
  refine ⟨inv_mul_cancel _,?_⟩
  rintro ⟨z,_,he⟩
  have h : sLayer⁻¹ * U = sLayer * sLayer := by
    rw [show U=sLayer⁻¹ from rfl,← _root_.mul_inv_rev]
    apply inv_eq_of_mul_eq_one_left
    apply Subtype.ext
    change (sLayer*sLayer).val * (sLayer*sLayer).val = 1
    rw [phase_budget.1,Qatlib.Foundations.PureStateMath.pauliZ_mul_self]
  rw [h,phase_budget.1] at he
  change Qatlib.Foundations.PureStateMath.PauliZ = z • (1 : Matrix Bool Bool ℂ) at he
  have h0 := congrFun (congrFun he false) false
  have h1 := congrFun (congrFun he true) true
  norm_num [Qatlib.Foundations.PureStateMath.PauliZ] at h0 h1
  rw [← h0] at h1
  norm_num at h1

end QatlibQuantumCircuits.DepthOpt12
