module

public import Mathlib.Data.Nat.Basic

/-! # Generate and propagate operations for carry lookahead

Trisetyarso and Van Meter, arXiv:0903.0748v2, §2.2, Eqs. (5)–(10).
-/

@[expose] public section

namespace QatlibQuantumCircuits.MbqcCla09

/-- The generate and propagate bits of a block. -/
structure Carry where
  gen : Bool
  prop : Bool

/-- The block's action on an incoming carry bit. -/
def Carry.apply (a : Carry) (cin : Bool) : Bool := a.gen || (a.prop && cin)

/-- Combine a higher block with its adjacent lower block. -/
def Carry.combine (high low : Carry) : Carry :=
  ⟨high.gen || (high.prop && low.gen), high.prop && low.prop⟩

/-- One bit uses XOR propagation and AND generation. -/
def Carry.bit (a b : Bool) : Carry := ⟨a && b, Bool.xor a b⟩

/-- Composition of the generator and propagator agrees with serial carries. -/
theorem apply_combine (high low : Carry) (cin : Bool) :
    (high.combine low).apply cin = high.apply (low.apply cin) := by
  obtain ⟨hg, hp⟩ := high
  obtain ⟨lg, lp⟩ := low
  cases hg <;> cases hp <;> cases lg <;> cases lp <;> cases cin <;> rfl

/-- Any parenthesization of three consecutive blocks gives the same pair. -/
theorem carry_assoc (high mid low : Carry) :
    (high.combine mid).combine low = high.combine (mid.combine low) := by
  obtain ⟨hg, hp⟩ := high
  obtain ⟨mg, mp⟩ := mid
  obtain ⟨lg, lp⟩ := low
  cases hg <;> cases hp <;> cases mg <;> cases mp <;> cases lg <;> cases lp <;> rfl

/-- Exclusive generate and propagate bits make the disjunction form agree
with the source's XOR carry and generate equations. -/
theorem xor_forms (high low : Carry) (cin : Bool)
    (h : (high.gen && high.prop) = false) :
    high.apply cin = Bool.xor high.gen (high.prop && cin) ∧
      (high.combine low).gen = Bool.xor high.gen (high.prop && low.gen) := by
  obtain ⟨hg, hp⟩ := high
  obtain ⟨lg, lp⟩ := low
  cases hg <;> cases hp <;> cases lg <;> cases cin <;> simp_all [Carry.apply, Carry.combine]

/-- Adjacent valid generate-propagate pairs retain exclusivity after merging. -/
theorem combine_exclusive (high low : Carry) (hh : (high.gen && high.prop) = false)
    (hl : (low.gen && low.prop) = false) :
    ((high.combine low).gen && (high.combine low).prop) = false := by
  obtain ⟨hg, hp⟩ := high
  obtain ⟨lg, lp⟩ := low
  cases hg <;> cases hp <;> cases lg <;> cases lp <;> simp_all [Carry.combine]

/-- The XOR sum and generated carry give the exact unsigned input sum. -/
theorem bit_sum (a b cin : Bool) :
    a.toNat + b.toNat + cin.toNat =
      (Bool.xor (Bool.xor a b) cin).toNat + 2 * ((Carry.bit a b).apply cin).toNat := by
  cases a <;> cases b <;> cases cin <;> rfl

end QatlibQuantumCircuits.MbqcCla09
