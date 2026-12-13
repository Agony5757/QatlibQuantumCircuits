module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Basic

/-! Counting finite sets contained in a coordinate box around a lattice site. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

@[expose] public section

namespace QatlibQuantumCircuits.LatticeDepth13

/-- Injecting the finite support into a product of coordinate intervals bounds its size by the
width raised to the dimension. -/
theorem box_card_bound (dimension radius : ℕ) (center : Fin dimension → ℤ)
    (points : Finset (Fin dimension → ℤ))
    (hl : ∀ y ∈ points, ∀ i, center i - (radius : ℤ) ≤ y i)
    (hu : ∀ y ∈ points, ∀ i, y i ≤ center i + (radius : ℤ)) :
    points.card ≤ (2 * radius + 1) ^ dimension := by
  let embedding (y : points) (i : Fin dimension) : Fin (2 * radius + 1) :=
    ⟨((y : Fin dimension → ℤ) i - center i + radius).toNat, by
      have lo := hl y y.property i
      have hi := hu y y.property i
      omega⟩
  have hinj : Function.Injective embedding := by
    intro y z h
    apply Subtype.ext
    funext i
    have hindex := congrArg (fun f : Fin dimension → Fin (2 * radius + 1) => (f i).val) h
    have hy := hl y y.property i
    have hz := hl z z.property i
    change ((y : Fin dimension → ℤ) i - center i + radius).toNat =
      ((z : Fin dimension → ℤ) i - center i + radius).toNat at hindex
    omega
  have hc := Fintype.card_le_of_injective embedding hinj
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using hc

end QatlibQuantumCircuits.LatticeDepth13
