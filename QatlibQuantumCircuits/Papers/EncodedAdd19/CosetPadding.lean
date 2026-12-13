module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Finset.Card

/-! Correct decoding below the largest padding label, as in the coset deviation bound. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

@[expose] public section

namespace QatlibQuantumCircuits.EncodedAdd19

/-- The physical word after register addition with the underlying binary wrap modulus. -/
def encodedAdd (registerWidth modulus g k label : ℕ) : ℕ :=
  (g + label * modulus + k) % registerWidth

/-- For every lower label and every valid offset and residue, there is no value or label error
when the register holds the whole padding range. -/
theorem offTopLabel_good (registerWidth modulus g k labels label : ℕ)
    (hg : g < modulus) (hk : k < modulus) (hl : label + 1 < labels)
    (hwidth : labels * modulus ≤ registerWidth) :
    encodedAdd registerWidth modulus g k label % modulus = (g + k) % modulus ∧
      encodedAdd registerWidth modulus g k label / modulus < labels := by
  have hm : 0 < modulus := by omega
  have hlim : g + label * modulus + k < labels * modulus := by
    have hmul := Nat.mul_le_mul_right modulus (show label + 2 ≤ labels by omega)
    rw [Nat.add_mul] at hmul
    omega
  rw [encodedAdd, Nat.mod_eq_of_lt (lt_of_lt_of_le hlim hwidth)]
  refine ⟨?_, (Nat.div_lt_iff_lt_mul hm).mpr hlim⟩
  rw [show g + label * modulus + k = g + k + label * modulus by omega,
    Nat.add_mul_mod_self_right]

/-- Any deviant in-range label is the largest label. -/
theorem badLabel_eq_top (registerWidth modulus g k labels label : ℕ)
    (hg : g < modulus) (hk : k < modulus) (hl : label < labels)
    (hwidth : labels * modulus ≤ registerWidth)
    (hbad : encodedAdd registerWidth modulus g k label % modulus ≠ (g + k) % modulus ∨
      labels ≤ encodedAdd registerWidth modulus g k label / modulus) :
    label = labels - 1 := by
  by_contra h
  obtain ⟨hvalue, hlabel⟩ :=
    offTopLabel_good registerWidth modulus g k labels label hg hk (by omega) hwidth
  exact hbad.elim (fun hv => hv hvalue) (fun hr => (not_le_of_gt hlabel) hr)

/-- The finite set of deviating padding labels has cardinality at most one. -/
theorem badLabels_card_le_one (registerWidth modulus g k labels : ℕ)
    (hg : g < modulus) (hk : k < modulus) (hwidth : labels * modulus ≤ registerWidth) :
    ((Finset.range labels).filter fun label =>
      encodedAdd registerWidth modulus g k label % modulus ≠ (g + k) % modulus ∨
        labels ≤ encodedAdd registerWidth modulus g k label / modulus).card ≤ 1 := by
  apply Finset.card_le_one_iff_subset_singleton.mpr
  refine ⟨labels - 1, ?_⟩
  intro label hlabel
  obtain ⟨hi, hbad⟩ := Finset.mem_filter.mp hlabel
  exact Finset.mem_singleton.mpr <|
    badLabel_eq_top registerWidth modulus g k labels label hg hk (Finset.mem_range.mp hi)
      hwidth hbad

end QatlibQuantumCircuits.EncodedAdd19
