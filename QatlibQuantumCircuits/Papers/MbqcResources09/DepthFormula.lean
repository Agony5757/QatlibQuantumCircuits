module

public import Mathlib.Data.Nat.Log

/-! # Measurement depth of a carry-lookahead resource formula

Trisetyarso, Van Meter and Itoh, arXiv:0901.3903v2, p. 1, Fig. 2.
-/

@[expose] public section

namespace QatlibQuantumCircuits.MbqcResources09

/-- The four logarithmic contributions and fixed measurement depth in
the quoted out-of-place circuit formula. -/
def measurementDepth (bits : ℕ) : ℕ :=
  Nat.log 2 bits + Nat.log 2 (bits - 1) + Nat.log 2 (bits / 3) +
    Nat.log 2 ((bits - 1) / 3) + 14

/-- The depth formula is bounded by four binary logarithms plus the
fixed contribution. For the source circuit use its valid positive widths. -/
theorem measurement_depth_le (bits : ℕ) :
    measurementDepth bits ≤ 4 * Nat.log 2 bits + 14 := by
  have h₁ := Nat.log_mono_right (b := 2) (Nat.sub_le bits 1)
  have h₂ := Nat.log_mono_right (b := 2) (Nat.div_le_self bits 3)
  have h₃ := Nat.log_mono_right (b := 2)
    ((Nat.div_le_self (bits - 1) 3).trans (Nat.sub_le bits 1))
  unfold measurementDepth
  omega

/-- The first depth contribution and fixed offset give the accompanying lower bound. -/
theorem measurement_depth_ge (bits : ℕ) :
    Nat.log 2 bits + 14 ≤ measurementDepth bits := by
  unfold measurementDepth
  omega

end QatlibQuantumCircuits.MbqcResources09
