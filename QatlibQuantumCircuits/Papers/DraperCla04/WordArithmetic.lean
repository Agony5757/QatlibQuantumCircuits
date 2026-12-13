module

public import QatlibQuantumCircuits.Papers.MbqcCla09.CarryNetworks

/-! # Carry status and exact addition of packed bit columns

Draper and collaborators, arXiv:quant-ph/0406142v1, §2.2 and the outgoing carry.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DraperCla04

open MbqcCla09

/-- Numerical value of one lane of a least-significant-bit-first word. -/
def laneValue (lane : Bool × Bool → Bool) : List (Bool × Bool) → ℕ
  | [] => 0
  | bits :: rest => (lane bits).toNat + 2 * laneValue lane rest

/-- Read the computed sum bits and the final carry as an unsigned word. -/
def sumValue : List (Bool × Bool) → Bool → ℕ
  | [], cin => cin.toNat
  | bits :: rest, cin =>
    let a := bits.1
    let b := bits.2
    (Bool.xor (Bool.xor a b) cin).toNat +
      2 * sumValue rest ((Carry.bit a b).apply cin)

/-- The three legal single-column cases kill, generate or propagate. -/
theorem carry_status (cin : Bool) :
    (Carry.bit false false).apply cin = false ∧
      (Carry.bit true true).apply cin = true ∧
      (Carry.bit false true).apply cin = cin ∧
      (Carry.bit true false).apply cin = cin := by
  cases cin <;> decide

/-- For every finite packed operand and arbitrary incoming carry, the
sum word including its high carry has exactly the input numerical sum. -/
theorem sum_word_exact (columns : List (Bool × Bool)) (cin : Bool) :
    sumValue columns cin =
      laneValue Prod.fst columns + laneValue Prod.snd columns + cin.toNat := by
  induction columns generalizing cin with
  | nil => simp [sumValue, laneValue]
  | cons bits rest ih =>
    simp only [sumValue, laneValue, ih]
    have hBit := bit_sum bits.1 bits.2 cin
    omega

end QatlibQuantumCircuits.DraperCla04
