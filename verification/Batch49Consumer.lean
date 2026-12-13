module

import QatlibQuantumCircuits.Papers.ActiveQram18.AddressCount
import QatlibQuantumCircuits.Papers.AncFreeArith25.FanoutLadder
import QatlibQuantumCircuits.Papers.BiasQram25.UniformComponent
import QatlibQuantumCircuits.Papers.EncodedAdd19.CosetPadding
import QatlibQuantumCircuits.Papers.LadderLink25.Ladder2
import QatlibQuantumCircuits.Papers.NonRestoring24.SignedRemainder
import QatlibQuantumCircuits.Papers.QquintToff23.FlagPhase
import QatlibQuantumCircuits.Papers.WorstArith21.HybridCosts

open QatlibQuantumCircuits

example (n : ℕ) : ActiveQram18.addressCount n + n + 1 = 2 ^ n :=
  ActiveQram18.addressCount_exact n

example (control : Bool) (bits : List Bool) :
    AncFreeArith25.accumulate false (AncFreeArith25.differences control bits) =
      bits.map (fun bit => control ^^ bit) :=
  AncFreeArith25.fanout_via_ladders control bits

example {α : Type} (s : Finset α) (data : α → Bool) (h : (s.card : ℝ) ≠ 0) :
    BiasQram25.signMean s data = 1 - 2 * ((s.filter fun a => data a = true).card : ℝ) / s.card :=
  BiasQram25.signMean_eq_bias s data h

example (w m g k n i : ℕ) (hg : g < m) (hk : k < m) (hi : i + 1 < n) (hw : n * m ≤ w) :
    EncodedAdd19.encodedAdd w m g k i % m = (g + k) % m ∧
      EncodedAdd19.encodedAdd w m g k i / m < n :=
  EncodedAdd19.offTopLabel_good w m g k n i hg hk hi hw

example (control : Bool) (wires : List (Bool × Bool)) :
    LadderLink25.restore control (LadderLink25.ladder control wires) = wires :=
  LadderLink25.restore_ladder control wires

example (d r : ℤ) (b : Bool) (hlo : -d ≤ r) (hhi : r < d) :
    NonRestoring24.restore d (NonRestoring24.step d r b) =
      (2 * NonRestoring24.restore d r + b.toNat) % d :=
  NonRestoring24.restore_step_eq_remainder d r b hlo hhi

example (a b c d e : Bool) :
    (QquintToff23.flag (QquintToff23.encode a b) (QquintToff23.encode c d) = 4 ∧ e = true) ↔
      (a && b && c && d && e) = true :=
  QquintToff23.five_bit_phase_label a b c d e

example (n : ℤ) :
    (4 * n + 1 + 4) * (3 + (n - 1) * (3 * n + 2)) = 12 * n ^ 3 + 11 * n ^ 2 - n + 5 :=
  WorstArith21.hybrid_KQT n
