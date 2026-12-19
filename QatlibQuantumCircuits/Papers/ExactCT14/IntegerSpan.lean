module

public import QatlibQuantumCircuits.Papers.ExactCT14.Roots
import Mathlib.Tactic.LinearCombination

/-!
# The ring of integral T-phase combinations

The concrete subring of ℂ keeps equality, matrix multiplication and conjugation in
the ambient scalars. Coordinates are listed in ascending powers of the phase.
-/

@[expose] public section

noncomputable section

namespace QatlibQuantumCircuits.ExactCT14

open Complex
open scoped ComplexConjugate

/-- The four coefficients of an integral cyclotomic scalar. -/
def coord (a b c d : ℤ) : ℂ := a + b * ζ + c * ζ ^ 2 + d * ζ ^ 3

/-- Product coordinates, reduced at the fourth power. -/
theorem coord_mul (a b c d e f g h : ℤ) :
    coord a b c d * coord e f g h =
      coord (a*e - b*h - c*g - d*f) (a*f + b*e - c*h - d*g)
        (a*g + b*f + c*e - d*h) (a*h + b*g + c*f + d*e) := by
  unfold coord
  push_cast
  linear_combination
    ((b : ℂ)*h + c*g + d*f + (c*h + d*g)*ζ + d*h*ζ^2) * phase_four

/-- Complex conjugation negates the coefficient of ω² as well as reversing the odd powers. -/
theorem coord_conj (a b c d : ℤ) : conj (coord a b c d) = coord a (-d) (-c) (-b) := by
  have h2 : conj (ζ ^ 2) = -ζ ^ 2 := by rw [phase_sq, Complex.conj_I]
  have h3 : conj (ζ ^ 3) = -ζ := by
    rw [← neg_neg (ζ ^ 3), ← conj_phase, map_neg, starRingEnd_self_apply]
  unfold coord
  simp only [map_add, map_mul, map_intCast, h2, h3, conj_phase, Int.cast_neg]
  ring

/-- The rational coordinate of the squared norm is a sum of four squares. -/
theorem coord_norm (a b c d : ℤ) :
    conj (coord a b c d) * coord a b c d =
      ((a^2 + b^2 + c^2 + d^2 : ℤ) : ℂ) +
        ((a*b + b*c + c*d - d*a : ℤ) : ℂ) * rTwo := by
  rw [coord_conj, coord_mul, rTwo_as_phase]
  unfold coord
  push_cast
  ring

/-- The concrete subring ℤ[ω] from Definition 1. -/
def cyclo : Subring ℂ where
  carrier := {x | ∃ a b c d : ℤ, x = coord a b c d}
  zero_mem' := ⟨0, 0, 0, 0, by simp [coord]⟩
  one_mem' := ⟨1, 0, 0, 0, by simp [coord]⟩
  add_mem' := by
    rintro _ _ ⟨a, b, c, d, rfl⟩ ⟨e, f, g, h, rfl⟩
    exact ⟨a+e, b+f, c+g, d+h, by unfold coord; push_cast; ring⟩
  neg_mem' := by
    rintro _ ⟨a, b, c, d, rfl⟩
    exact ⟨-a, -b, -c, -d, by unfold coord; push_cast; ring⟩
  mul_mem' := by
    rintro _ _ ⟨a, b, c, d, rfl⟩ ⟨e, f, g, h, rfl⟩
    exact ⟨_, _, _, _, coord_mul a b c d e f g h⟩

/-- Every integral scalar has coordinates. -/
theorem coords {x : ℂ} (hx : x ∈ cyclo) : ∃ a b c d, x = coord a b c d := hx

/-- Coordinate combinations are integral. -/
theorem coord_mem (a b c d : ℤ) : coord a b c d ∈ cyclo := ⟨a, b, c, d, rfl⟩

/-- The phase is integral. -/
theorem phase_mem : ζ ∈ cyclo := ⟨0, 1, 0, 0, by simp [coord]⟩

/-- The square root is integral. -/
theorem rTwo_mem : rTwo ∈ cyclo := by
  rw [rTwo_as_phase]
  exact cyclo.sub_mem phase_mem (cyclo.pow_mem phase_mem _)

/-- The imaginary unit is integral. -/
theorem i_mem : I ∈ cyclo := phase_sq ▸ cyclo.pow_mem phase_mem 2

/-- The denominator base is integral. -/
theorem delta_mem : δ ∈ cyclo := cyclo.add_mem cyclo.one_mem phase_mem

/-- Closure of the cyclotomic integers under complex conjugation. -/
theorem conj_mem {x : ℂ} (h : x ∈ cyclo) : conj x ∈ cyclo := by
  obtain ⟨a,b,c,d,rfl⟩ := coords h
  rw [coord_conj]
  exact coord_mem _ _ _ _

/-- Association of the square root with the square of δ, in both directions. -/
theorem delta_associates :
    (∃ u ∈ cyclo, δ ^ 2 = rTwo * u) ∧ (∃ v ∈ cyclo, rTwo = δ ^ 2 * v) := by
  refine ⟨⟨1 + ζ + ζ ^ 2, cyclo.add_mem delta_mem (cyclo.pow_mem phase_mem _), ?_⟩,
    ⟨1 - ζ ^ 2 + ζ ^ 3, cyclo.add_mem (cyclo.sub_mem cyclo.one_mem
      (cyclo.pow_mem phase_mem _)) (cyclo.pow_mem phase_mem _), ?_⟩⟩
  · rw [rTwo_as_phase]
    unfold δ
    linear_combination (ζ + 1) * phase_four
  · rw [rTwo_as_phase]
    unfold δ
    linear_combination -(1 + ζ) * phase_four

/-- Four factors of δ divide two. -/
theorem two_delta : ∃ v ∈ cyclo, (2 : ℂ) = δ ^ 4 * v := by
  obtain ⟨v, hv, he⟩ := delta_associates.2
  exact ⟨v ^ 2, cyclo.pow_mem hv 2, by rw [← rTwo_sq, he]; ring⟩

end QatlibQuantumCircuits.ExactCT14
