module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Algebra.Group.Basic

/-! # Telescoping local approximation nets

Nagy, arXiv:quant-ph/0606077v1, §2, Lemma 2.4(1).
-/

@[expose] public section

namespace QatlibQuantumCircuits.SkImplement06

variable {G : Type*} [Group G] [PseudoMetricSpace G]

/-- Every group element within the stated radius of the identity is approximated
by some element of the set at the stated tolerance. -/
def LocalNet (cover : Set G) (radius tolerance : ℝ) : Prop :=
  ∀ x, dist x 1 ≤ radius → ∃ a ∈ cover, dist x a ≤ tolerance

/-- If the first tolerance fits inside the second radius, composing two local
nets yields the first radius and the second tolerance. -/
theorem telescope {first second : Set G} {r₁ δ₁ r₂ δ₂ : ℝ}
    (left_dist : ∀ g x y : G, dist (g * x) (g * y) = dist x y)
    (hfirst : LocalNet first r₁ δ₁) (hsecond : LocalNet second r₂ δ₂) (fits : δ₁ ≤ r₂) :
    LocalNet {x | ∃ a ∈ first, ∃ b ∈ second, a * b = x} r₁ δ₂ := by
  intro target close
  obtain ⟨a, ha, aprox⟩ := hfirst target close
  have residual : dist (a⁻¹ * target) 1 = dist target a := by
    rw [← left_dist a (a⁻¹ * target) 1, ← mul_assoc, mul_inv_cancel, one_mul, mul_one]
  obtain ⟨b, hb, bprox⟩ := hsecond (a⁻¹ * target) (residual.trans_le (aprox.trans fits))
  refine ⟨a * b, ⟨a, ha, b, hb, rfl⟩, ?_⟩
  rw [← left_dist a⁻¹, ← mul_assoc, inv_mul_cancel, one_mul]
  exact bprox

end QatlibQuantumCircuits.SkImplement06
