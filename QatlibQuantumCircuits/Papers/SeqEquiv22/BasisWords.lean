module

public import Mathlib.LinearAlgebra.Multilinear.Basis

/-! # Checking multilinear responses on basis words

Wang, Li and Ying, arXiv:1811.07722v3, Theorem 5.1, step (ii) and
Appendix B. The response for a fixed output word is multilinear in the
inputs, so a basis can be chosen for each input position.
-/

@[expose] public section

namespace QatlibQuantumCircuits.SeqEquiv22

/-- Two multilinear responses agree on every input tuple if and only
if they agree on every tuple of basis vectors. -/
theorem responses_eq_iff_basis_words {R I : Type*} [CommSemiring R] [Finite I]
    {M : I → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    {O : Type*} [AddCommMonoid O] [Module R O] {J : I → Type*}
    (basis : ∀ i, Module.Basis (J i) R (M i))
    (left right : MultilinearMap R M O) :
    left = right ↔ ∀ word : ∀ i, J i, left (fun i => basis i (word i)) =
      right (fun i => basis i (word i)) := by
  constructor
  · rintro rfl word
    rfl
  · exact Module.Basis.ext_multilinear basis

end QatlibQuantumCircuits.SeqEquiv22
