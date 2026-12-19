module

public import QatlibQuantumCircuits.Papers.DepthOpt12.MeetInMiddle
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Basic.Complex.Basic

/-!
# Exact meets on the clean input columns

For an encoding J, the equation V W J = J U is equivalent to a collision
between V† J U and W J. All rows are retained. Neither half has to preserve
the clean subspace by itself.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.DepthOpt12

open Matrix

variable {I K : Type*} [Fintype I] [Fintype K] [DecidableEq K]

/-- Standard basis embedding, including the clean-zero ancilla convention. -/
def embedColumns (a : I → K) : Matrix K I ℂ := Matrix.of fun y x => if y=a x then 1 else 0

omit [Fintype I] in
/-- Right multiplication by the embedding selects entire columns. -/
theorem insert_cols (a : I → K) (B : Matrix K K ℂ) (y : K) (x : I) :
    (B * embedColumns a) y x = B y (a x) := by
  simp [embedColumns,mul_apply]

omit [Fintype K] in
/-- Left multiplication embeds rows, including zeros away from the image. -/
theorem insert_rows {a : I → K} (ha : Function.Injective a) (U : Matrix I I ℂ)
    (y x : I) : (embedColumns a * U) (a y) x = U y x := by
  classical
  simp [embedColumns,mul_apply,ha.eq_iff]

omit [Fintype K] in
theorem insert_off {a : I → K} {y : K} (hy : ∀ x, y ≠ a x) (U : Matrix I I ℂ) (x : I) :
    (embedColumns a * U) y x = 0 := by simp [embedColumns,mul_apply,hy]

/-- A translated collision at one particular pair of factors. -/
theorem clean_collision (J : Matrix K I ℂ) (U : Matrix I I ℂ) (V W : unitaryGroup K ℂ) :
    (V.val * W.val) * J = J * U ↔ V.valᴴ * (J * U) = W.val * J := by
  have e := mem_unitaryGroup_iff'.mp V.property
  have f := mem_unitaryGroup_iff.mp V.property
  rw [star_eq_conjTranspose] at e f
  constructor
  · intro h
    rw [← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc,e,one_mul]
  · intro h
    rw [Matrix.mul_assoc,← h,← Matrix.mul_assoc,f,Matrix.one_mul]

/-- Section 3.2 for full exact-depth sets, with reconstruction in both
directions. J can select any common clean input subspace. -/
theorem clean_meet (S : Set (unitaryGroup K ℂ)) (d e : ℕ)
    (J : Matrix K I ℂ) (U : Matrix I I ℂ) :
    (∃ M ∈ depthSet S (d+e), M.val * J = J * U) ↔
    ∃ V ∈ depthSet S d, ∃ W ∈ depthSet S e, V.valᴴ * (J * U) = W.val * J := by
  constructor
  · rintro ⟨M,hm,he⟩
    obtain ⟨V,hv,W,hw,h⟩ := (split_iff S d e M).mp hm
    have hp : V * W = M := by rw [← h,mul_inv_cancel_left]
    exact ⟨V,hv,W,hw,(clean_collision J U V W).mp (by
      change (V*W).val * J = _
      rw [hp,he])⟩
  · rintro ⟨V,hv,W,hw,he⟩
    refine ⟨V*W,(split_iff _ _ _ _).mpr ⟨V,hv,W,hw,?_⟩,(clean_collision J U V W).mpr he⟩
    rw [inv_mul_cancel_left]

end QatlibQuantumCircuits.DepthOpt12
