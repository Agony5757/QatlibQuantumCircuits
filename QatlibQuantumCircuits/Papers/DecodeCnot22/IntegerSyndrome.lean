module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic

/-! # Integer constraints for binary syndrome decoding

Goubault de Brugière et al., arXiv:2201.06457v1, §3.1.1, Eq. (2).
-/

@[expose] public section

namespace QatlibQuantumCircuits.DecodeCnot22

open scoped Matrix

/-- A natural row sum has binary residue equal to a bit just when it equals
that bit plus an even nonnegative integer slack. -/
theorem row_slack (sum bit : ℕ) (hbit : bit < 2) :
    (sum : ZMod 2) = (bit : ZMod 2) ↔ ∃ t : ℕ, sum = bit + 2 * t := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hbit]
  constructor
  · intro h
    exact ⟨sum / 2, by omega⟩
  · rintro ⟨t, ht⟩
    omega

/-- In a whole syndrome system, rowwise slack variables enforce exactly the binary
matrix product constraints, with no extra solutions on the selector vector. -/
theorem syndrome_slack {I J : Type*} [Fintype J]
    (H : Matrix I J ℕ) (x : J → ℕ) (s : I → ℕ) (hs : ∀ i, s i < 2) :
    (∀ i, ((H *ᵥ x) i : ZMod 2) = (s i : ZMod 2)) ↔
      ∃ t : I → ℕ, ∀ i, (H *ᵥ x) i = s i + 2 * t i := by
  classical
  constructor
  · intro h
    exact ⟨fun i => Classical.choose ((row_slack _ _ (hs i)).mp (h i)),
      fun i => Classical.choose_spec ((row_slack _ _ (hs i)).mp (h i))⟩
  · rintro ⟨t, ht⟩ i
    exact (row_slack _ _ (hs i)).mpr ⟨t i, ht i⟩

end QatlibQuantumCircuits.DecodeCnot22
