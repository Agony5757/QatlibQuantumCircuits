module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The finite integer orthogonality predicate used by the circuit's success flag. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

@[expose] public section

open scoped BigOperators
namespace QatlibQuantumCircuits.OrthVectors19

/-- The dot product of vectors with Boolean coordinates interpreted as naturals. -/
def dot {I : Type*} (coordinates : Finset I) (u v : I → Bool) : ℕ :=
  ∑ i ∈ coordinates, (u i).toNat * (v i).toNat

/-- For any finite coordinate set the dot product vanishes precisely when no selected
coordinate is one in both vectors. -/
theorem dot_eq_zero_iff {I : Type*} (coordinates : Finset I) (u v : I → Bool) :
    dot coordinates u v = 0 ↔ ∀ i ∈ coordinates, (u i && v i) = false := by
  rw [dot, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  have pointwise (a b : Bool) : a.toNat * b.toNat = 0 ↔ (a && b) = false := by
    cases a <;> cases b <;> decide
  exact ⟨fun h i hi => (pointwise (u i) (v i)).mp (h i hi),
    fun h i hi => (pointwise (u i) (v i)).mpr (h i hi)⟩

/-- The Boolean zero test reports true exactly for the same no-intersection condition. -/
theorem flag_matches {I : Type*} (coordinates : Finset I) (u v : I → Bool) :
    decide (dot coordinates u v = 0) = true ↔
      ∀ i ∈ coordinates, (u i && v i) = false := by
  exact decide_eq_true_iff.trans (dot_eq_zero_iff coordinates u v)

end QatlibQuantumCircuits.OrthVectors19
