module

public import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-! # Soundness of an identity template

Maslov, Dueck, Miller and Negrevergne, arXiv:quant-ph/0604001v2,
Appendix A, Lemmas 1, 3 and 4. Products are taken in gate-word order.
-/

@[expose] public section

namespace QatlibQuantumCircuits.LevelCompact08

/-- Reversing the gates and inverting each one implements the inverse product. -/
theorem reverse_inverse_prod {G : Type*} [Group G] (gates : List G) :
    (gates.reverse.map Inv.inv).prod = gates.prod⁻¹ := by
  induction gates with
  | nil => simp
  | cons gate gates ih =>
      rw [List.reverse_cons, List.map_append, List.prod_append, ih]
      simp [mul_inv_rev]

/-- An identity template permits replacing its prefix by the reversed,
inverted suffix, in any surrounding product of gates. -/
theorem substitute_identity_template {G : Type*} [Group G]
    (before front back after : List G) (identityWord : (front ++ back).prod = 1) :
    ((before ++ front) ++ after).prod =
      ((before ++ back.reverse.map Inv.inv) ++ after).prod := by
  have inverse : front.prod = back.prod⁻¹ := by
    rw [List.prod_append] at identityWord
    exact eq_inv_of_mul_eq_one_left identityWord
  simp only [List.prod_append, reverse_inverse_prod, inverse]

/-- Rotating a split identity word preserves its identity action. -/
theorem rotate_identity_template {G : Type*} [Group G]
    (front back : List G) (identityWord : (front ++ back).prod = 1) :
    (back ++ front).prod = 1 := by
  rw [List.prod_append] at identityWord ⊢
  rw [eq_inv_of_mul_eq_one_left identityWord, mul_inv_cancel]

end QatlibQuantumCircuits.LevelCompact08
