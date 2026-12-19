module

public import QatlibQuantumCircuits.Papers.ExactCT14.Denominators
import Mathlib.Tactic.LinearCombination

/-!
# Elementary operators of one or two levels

Every instruction acts on actual coordinates. Distinctness of the two levels is
part of the instruction, so both the matrix identities and the later compiler
refer to legal pairs.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ExactCT14

open Matrix
open scoped ComplexConjugate

/-- The elementary alphabet of Definition 8. -/
inductive Elem (ι : Type*) where
  | phase (i : ι)
  | swap (i j : ι) (ne : i ≠ j)
  | had (i j : ι) (ne : i ≠ j)

namespace Elem

variable {ι : Type*} [DecidableEq ι]

/-- Operation on one column vector. -/
def act (g : Elem ι) (v : ι → ℂ) (k : ι) : ℂ :=
  match g with
  | .phase i => if k=i then ζ * v i else v k
  | .swap i j _ => if k=i then v j else if k=j then v i else v k
  | .had i j _ => if k=i then (v i + v j) / rTwo
    else if k=j then (v i - v j) / rTwo else v k

/-- The matrix of one elementary operation. -/
def mat (g : Elem ι) : Matrix ι ι ℂ := Matrix.of fun k l => g.act (fun i => (1 : Matrix ι ι ℂ) i l) k

theorem symmetric (g : Elem ι) : g.matᵀ = g.mat := by
  ext k l
  simp only [transpose_apply, mat, of_apply, one_apply]
  cases g <;> simp only [act] <;> split_ifs <;> grind

variable [Fintype ι]

/-- Matrix-vector interpretation on arbitrary complex amplitudes. -/
theorem mat_vec (g : Elem ι) (v : ι → ℂ) : g.mat *ᵥ v = g.act v := by
  have sd (f : ι → ℂ) : ∑ x, f x / rTwo = (∑ x, f x) / rTwo := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
  funext k
  rw [mulVec,dotProduct]
  simp only [mat,of_apply]
  cases g <;> simp only [act] <;> split_ifs <;>
    simp [one_apply, div_mul_eq_mul_div, add_mul, sub_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, sd, ite_mul]

/-- Matrix multiplication implements the stated action on every column. -/
theorem mat_mul (g : Elem ι) (U : Matrix ι ι ℂ) (i j : ι) :
    (g.mat * U) i j = g.act (fun k => U k j) i := by
  exact congrFun (mat_vec g (fun k => U k j)) i

/-- Exchange is self-inverse. -/
theorem swap_sq (i j : ι) (h : i ≠ j) : (swap i j h).mat * (swap i j h).mat = 1 := by
  ext x y
  rw [mat_mul]
  by_cases hx : x = i
  · subst x; simp [mat,act,Ne.symm h]
  by_cases hy : x = j
  · subst x; simp [mat,act,Ne.symm h]
  simp [mat,act,hx,hy]

private theorem had_left (x y : ℂ) :
    ((x+y)/rTwo + (x-y)/rTwo)/rTwo = x := by
  rw [← add_div, div_div, ← pow_two, rTwo_sq]
  ring

private theorem had_right (x y : ℂ) :
    ((x+y)/rTwo - (x-y)/rTwo)/rTwo = y := by
  rw [← sub_div, div_div, ← pow_two, rTwo_sq]
  ring

/-- The normalized two-level Hadamard is self-inverse. -/
theorem had_sq (i j : ι) (h : i ≠ j) : (had i j h).mat * (had i j h).mat = 1 := by
  ext x y
  rw [mat_mul]
  by_cases hx : x = i
  · subst x; simp [mat,act,Ne.symm h,had_left]
  by_cases hy : x = j
  · subst x; simp [mat,act,Ne.symm h,had_right]
  simp [mat,act,hx,hy]

/-- Each letter is unitary in the standard complex matrix model. -/
theorem unitary (g : Elem ι) : g.mat ∈ unitaryGroup ι ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  have adj : g.matᴴ = g.mat.map (starRingEnd ℂ) := by
    ext i j
    rw [conjTranspose_apply, map_apply, Complex.star_def]
    exact congrArg (starRingEnd ℂ) (congrFun (congrFun g.symmetric i) j)
  rw [adj]
  cases g with
  | phase i =>
    ext x y
    rw [mat_mul]
    by_cases hx : x = i
    · subst x
      by_cases hy : i=y <;> simp [act,mat,one_apply,hy, mul_comm ζ,phase_norm]
    · simp [act,hx,mat,one_apply]
  | swap i j h =>
    convert swap_sq i j h using 2
    ext x y
    simp only [Matrix.map_apply,mat,of_apply,act,one_apply]
    split_ifs <;> simp
  | had i j h =>
    convert had_sq i j h using 2
    ext x y
    simp only [Matrix.map_apply,mat,of_apply,act,one_apply]
    split_ifs <;> simp

end Elem

end QatlibQuantumCircuits.ExactCT14
