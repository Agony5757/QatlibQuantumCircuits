module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.MomentSupport

/-!
# Exact joint-omission formula without an even parity relation
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ApproxDiag24

open Moments Finset Real

variable {V : Type*}

def NoEven (A : Finset (Mask V)) : Prop :=
  ∀ U ⊆ A, U.card % 2 = 0 → (∑ s ∈ U, s) = 0 → U = ∅

theorem NoEven.subset {A B : Finset (Mask V)} (ha : NoEven A) (he : B ⊆ A) : NoEven B :=
  fun U hu => ha U (hu.trans he)

theorem up_to_three {A : Finset (Mask V)} (h : A.card ≤ 3) : NoEven A := by
  classical
  intro U hu hp hz
  have hc := card_le_card hu
  by_contra hn
  have hn' := card_pos.mpr (nonempty_iff_ne_empty.mpr hn)
  obtain ⟨s,t,hne,rfl⟩ := card_eq_two.mp (show U.card = 2 by omega)
  rw [sum_pair hne] at hz
  exact hne (by simpa [hz] using (cancel t s).symm)

variable [Fintype V]

theorem NoEven.not_sum {A : Finset (Mask V)} {s : Mask V} (hs : s ∉ A)
    (h : NoEven (insert s A)) : ¬ CanSum A s 1 := by
  rintro ⟨U,hu,hc,he⟩
  have hn : s ∉ U := fun h' => hs (hu h')
  apply insert_ne_empty s U
  apply h _ (insert_subset_insert s hu)
  · rw [card_insert_of_notMem hn]
    omega
  · rw [sum_insert hn,he]
    funext i
    exact (show ∀ x : ZMod 2, x+x = 0 by decide) (s i)

variable [DecidableEq V]

theorem no_correlation (a : Angles V) {A : Finset (Mask V)} (ha : NoEven A) :
    C (series (restrict a A)) 0 = ∏ s ∈ A, cos (a s) := by
  induction A using Finset.induction with
  | empty =>
    have he : series (restrict a ∅) = 0 := by funext x; simp [selected]
    simp [he,c_zero]
  | @insert s A hs ih =>
    have hn := (support a A s).2 (NoEven.not_sum hs ha)
    rw [insert_mode a hs,c_add,zero_add,hn,zero_mul,sub_zero,ih (ha.subset (subset_insert ..)),
      prod_insert hs,mul_comm]

theorem product_error (a : Angles V) (S : Finset (Mask V)) (h : NoEven Sᶜ) :
    loss a S ^ 2 = (1 - ∏ s ∈ Sᶜ, cos (a s))/2 := by
  rw [correlation,no_correlation a h]

end QatlibQuantumCircuits.ApproxDiag24
