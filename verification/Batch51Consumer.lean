module

import QatlibQuantumCircuits.Papers.BoundedQram24.BlockBudget
import QatlibQuantumCircuits.Papers.ConstantAdd25.MajoritySlice
import QatlibQuantumCircuits.Papers.IsingMaps04.MeanPopulation
import QatlibQuantumCircuits.Papers.QuantumDict22.ExtractPair
import QatlibQuantumCircuits.Papers.RnsAdder24.NeighborModuli
import QatlibQuantumCircuits.Papers.TimeBin14.ImpedanceMatch
import QatlibQuantumCircuits.Papers.WalshDvr26.SignedTranslation
import QatlibQuantumCircuits.Papers.WindowArith19.ProductWindows

open QatlibQuantumCircuits

example (k : ℕ) (s : ℝ) (h : 0 < s) :
    (k : ℝ) * Real.sqrt s = ((k : ℝ) * s) / Real.sqrt s :=
  BoundedQram24.equal_block_budget k s h

example (b : Bool) :
    (Bool.xor true b, ConstantAdd25.majority true b false) = (!b, b) :=
  ConstantAdd25.odd_low_bit b

example (pulses : List ℂ) (initial : ℂ) :
    IsingMaps04.meanPopulation pulses initial = Complex.normSq initial +
      (pulses.map Complex.normSq).sum :=
  IsingMaps04.meanPopulation_exact pulses initial

example {A V : Type} [DecidableEq A] (q : A) (v : V)
    (before after : List (A × V)) (h : ∀ e ∈ before, e.1 ≠ q) :
    QuantumDict22.extract q (before ++ (q, v) :: after) =
      (some (q, v), before ++ after) :=
  QuantumDict22.extract_of_match q v before after h

example (n : ℕ) (h : 0 < n) : Nat.Coprime (2 ^ n - 1) (2 ^ n + 1) :=
  (RnsAdder24.neighbor_moduli_coprime n h).2.2

example (x : ℝ) (h : 0 ≤ x) : TimeBin14.transmission x = 1 ↔ x = 1 :=
  TimeBin14.perfect_transmission_iff x h

example (n : ℕ) (p : Bool) (w a : ZMod (2 ^ n)) :
    WalshDvr26.flip n p (WalshDvr26.flip n p w + a) = w + (if p then -a else a) :=
  WalshDvr26.parity_signed_translation n p w a

example (r k target : ℕ) (words : List ℕ) :
    WindowArith19.addWindows r words k target = target + k * WindowArith19.wordValue r words :=
  WindowArith19.addWindows_exact r words k target
