module

public import QatlibQuantumCircuits.Papers.DepthOpt12.ExactSample
import Mathlib.Tactic.LinearCombination

/-!
# A projective invariant of Clifford words

Write 'Gaussian' for the property that a single nonzero scalar makes all
entries Gaussian integers. It survives products and changes of overall
phase. A pair of entries with ratio ω or √2 excludes the property.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.DepthOpt12.Hardware

open ExactCT14 Matrix Complex Check

def integralI : Subring ℂ where
  carrier := {z | ∃ a b : ℤ, z = a + b*I}
  zero_mem' := ⟨0,0,by simp⟩
  one_mem' := ⟨1,0,by simp⟩
  neg_mem' := by
    rintro _ ⟨a,b,rfl⟩
    exact ⟨-a,-b,by push_cast; ring⟩
  add_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    exact ⟨a+c,b+d,by push_cast; ring⟩
  mul_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    refine ⟨a*c-b*d,a*d+b*c,?_⟩
    push_cast
    linear_combination b*d*I_sq

theorem i_integral : I ∈ integralI := ⟨0,1,by simp⟩

private theorem as_even {z : ℂ} (h : z ∈ integralI) :
    ∃ a b : ℤ, z = (Coeff.mk a 0 b 0).val := by
  obtain ⟨a,b,rfl⟩ := h
  exact ⟨a,b,by simp [Coeff.val,coord,phase_sq]⟩

theorem irrational_ratio {z : ℂ} (h : z ∈ integralI) (hn : z ≠ 0) : z*ζ ∉ integralI := by
  intro he
  obtain ⟨a,b,ha⟩ := as_even h
  obtain ⟨c,d,hb⟩ := as_even he
  rw [mul_comm,ha,← timesT_val] at hb
  have q := numerator_injective hb
  simp [timesT] at q
  obtain ⟨_,rfl,_,rfl⟩ := q
  simp [Coeff.val,coord,hn] at ha

theorem root_ratio {z : ℂ} (h : z ∈ integralI) (hn : z ≠ 0) : z*rTwo ∉ integralI := by
  intro he
  have e : (z*rTwo)*ζ = z*(1+I) := by
    rw [mul_assoc,phase_formula]
    linear_combination z*(1+I)/2 * rTwo_sq
  exact irrational_ratio he (mul_ne_zero hn rTwo_ne)
    (e.symm ▸ integralI.mul_mem h (integralI.add_mem integralI.one_mem i_integral))

variable {α : Type*}

/-- A common scale factor, without a bound on its size. -/
def Gaussian (U : Matrix α α ℂ) : Prop := ∃ z : ℂ, z ≠ 0 ∧ ∀ i j, z * U i j ∈ integralI

theorem Gaussian.scale {U : Matrix α α ℂ} (h : Gaussian U) {z : ℂ} (hz : z ≠ 0) :
    Gaussian (z • U) := by
  obtain ⟨c,hc,he⟩ := h
  exact ⟨c/z,div_ne_zero hc hz,fun i j => by
    rw [Matrix.smul_apply,smul_eq_mul,← mul_assoc,div_mul_cancel₀ _ hz]
    exact he i j⟩

theorem Gaussian.mul [Fintype α] {U V : Matrix α α ℂ} (h : Gaussian U) (k : Gaussian V) :
    Gaussian (U * V) := by
  obtain ⟨a,ha,hu⟩ := h
  obtain ⟨b,hb,hv⟩ := k
  refine ⟨a*b,mul_ne_zero ha hb,fun i j => ?_⟩
  rw [mul_apply,Finset.mul_sum]
  apply integralI.sum_mem
  intro l _
  rw [mul_mul_mul_comm]
  exact integralI.mul_mem (hu i l) (hv l j)

theorem Gaussian.one [DecidableEq α] : Gaussian (1 : Matrix α α ℂ) := by
  refine ⟨1,one_ne_zero,fun i j => ?_⟩
  rw [one_mul,one_apply]
  split
  · exact integralI.one_mem
  · exact integralI.zero_mem

theorem Gaussian.no_phase {U : Matrix α α ℂ} (h : Gaussian U)
    {i j k l : α} (e : U i j = 1) (f : U k l = ζ) : False := by
  obtain ⟨a,ha,hu⟩ := h
  exact irrational_ratio (by simpa [e] using hu i j) ha (by rw [← f]; exact hu _ _)

theorem Gaussian.no_half {U : Matrix α α ℂ} (h : Gaussian U)
    {i j k l : α} (e : U i j = 1) (f : U k l = rTwo⁻¹) : False := by
  obtain ⟨a,ha,hu⟩ := h
  have hm : a*rTwo⁻¹ ∈ integralI := by rw [← f]; exact hu _ _
  apply root_ratio hm (mul_ne_zero ha (inv_ne_zero rTwo_ne))
  rw [mul_assoc,inv_mul_cancel₀ rTwo_ne,mul_one]
  simpa [e] using hu i j

end QatlibQuantumCircuits.DepthOpt12.Hardware
