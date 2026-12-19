module

public import QatlibQuantumCircuits.Papers.DepthOpt12.ExactColumns
public import QatlibQuantumCircuits.Papers.ExactCT14.Decomposition

/-!
# The eight possible exact global phases

Apply the dimension-one case of exact synthesis. A one-dimensional
elementary word cannot contain either a swap or a two-level Hadamard.
All matrix entries of a physical word are dyadic cyclotomic numbers.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.DepthOpt12.Hardware

open Check Matrix ExactCT14 Qatlib.Foundations.PureStateMath
open scoped ComplexConjugate

private theorem scalar_product (w : List (Elem Unit)) : product w () () = ζ^w.length := by
  induction w with
  | nil => simp
  | cons g w ih =>
    cases g with
    | phase i =>
      cases i
      rw [ExactCT14.product_cons,mul_apply,List.length_cons,pow_succ']
      simp [Elem.mat,Elem.act,ih]
    | swap i j h | had i j h => exact (h (Subsingleton.elim _ _)).elim

/-- A unit-modulus element of the dyadic coefficient ring is a power of ω. -/
theorem scalar_phase {z : ℂ} (h : Dyadic z) (hz : conj z * z = 1) :
    ∃ k : ℕ, k < 8 ∧ z = ζ^k := by
  let U : Matrix Unit Unit ℂ := Matrix.of fun _ _ => z
  have hu : U ∈ unitaryGroup Unit ℂ := by
    rw [mem_unitaryGroup_iff',star_eq_conjTranspose]
    ext i j
    simp [U,mul_apply,hz]
  obtain ⟨_,w,_,_,hw⟩ := dyadic_synthesis (by simp) hu (fun _ _ => h)
  refine ⟨w.length % 8,Nat.mod_lt _ (by decide),?_⟩
  have e := scalar_product w
  rw [hw] at e
  change z = ζ^w.length at e
  rw [e]
  conv_lhs => rw [← Nat.mod_add_div w.length 8,pow_add,pow_mul,phase_eight,one_pow,mul_one]

theorem scalar_period {z : ℂ} (h : Dyadic z) (hz : conj z * z = 1) : z^8 = 1 := by
  obtain ⟨k,_,rfl⟩ := scalar_phase h hz
  rw [← pow_mul,Nat.mul_comm,pow_mul,phase_eight,one_pow]

theorem dyadic_product {x y : ℂ} (hx : Dyadic x) (hy : Dyadic y) : Dyadic (x*y) := by
  obtain ⟨n,h⟩ := hx
  obtain ⟨m,g⟩ := hy
  exact ⟨n+m,by rw [pow_add,mul_mul_mul_comm]; exact cyclo.mul_mem h g⟩

theorem dyadic_integral {x : ℂ} (hx : x ∈ cyclo) : Dyadic x :=
  ⟨0,by simpa using hx⟩

theorem dyadic_conj {x : ℂ} (hx : Dyadic x) : Dyadic (conj x) := by
  obtain ⟨n,h⟩ := hx
  exact ⟨n,by simpa [show conj (2:ℂ) = 2 by rw [← one_add_one_eq_two,map_add,map_one]] using conj_mem h⟩

theorem dyadic_diff {x y : ℂ} (hx : Dyadic x) (hy : Dyadic y) : Dyadic (x-y) := by
  obtain ⟨n,h⟩ := hx
  obtain ⟨m,g⟩ := hy
  refine ⟨n+m,?_⟩
  rw [mul_sub,pow_add]
  apply cyclo.sub_mem
  · rw [mul_comm ((2:ℂ)^n),mul_assoc]
    exact cyclo.mul_mem (cyclo.pow_mem (by norm_num) _) h
  · rw [mul_assoc]
    exact cyclo.mul_mem (cyclo.pow_mem (by norm_num) _) g

variable {W : Type} [DecidableEq W] [Fintype W]

/-- A power of two clears every denominator of a physical word. -/
theorem entry_dyadic (w : List (Instr W)) (x y : Register W) : Dyadic ((value w).val y x) := by
  refine ⟨hcount w,?_⟩
  have h : (eval w (column x) y).val ∈ cyclo := coord_mem _ _ _ _
  rw [coefficient] at h
  rw [← rTwo_sq,← pow_mul,Nat.mul_comm,pow_mul,pow_two,mul_assoc]
  exact cyclo.mul_mem (cyclo.pow_mem rTwo_mem _) h

/-- If a unitary target and the circuit share a known unit entry up to
a factor z, that factor has a representative among the eight powers. -/
theorem global_phase {w : List (Instr W)} {z : ℂ} (hz : conj z * z = 1)
    {x y : Register W} (he : (value w).val y x = z) :
    ∃ k : ℕ, k < 8 ∧ z = ζ^k :=
  scalar_phase (he ▸ entry_dyadic w x y) hz

end QatlibQuantumCircuits.DepthOpt12.Hardware
