module

public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Algebra.Group.Basic

/-! # Recovering the square of the Cartan factor

Drury and Love, arXiv:0806.4015v1, §2, Eq. (7) and Theorem 2.
-/

@[expose] public section

namespace QatlibQuantumCircuits.CartanQsd08

/-- In a Cartan decomposition, the involution-fixed factor cancels and the
involution-inverted factor is recovered up to its square. -/
theorem factor_square {G : Type*} [Group G] (θ : G →* G) {K M : G}
    (fixed : θ K = K) (inverted : θ M = M⁻¹) :
    θ ((K * M)⁻¹) * (K * M) = M ^ 2 := by
  rw [mul_inv_rev, map_mul, map_inv, map_inv, fixed, inverted, inv_inv]
  simp [mul_assoc, pow_two]

/-- The squares from two Cartan factorizations agree when the factorizations
represent the same group element. -/
theorem squares_agree {G : Type*} [Group G] (θ : G →* G) {K L M N : G}
    (hK : θ K = K) (hL : θ L = L) (hM : θ M = M⁻¹) (hN : θ N = N⁻¹)
    (same : K * M = L * N) : M ^ 2 = N ^ 2 := by
  rw [← factor_square θ hK hM, same, factor_square θ hL hN]

end QatlibQuantumCircuits.CartanQsd08
