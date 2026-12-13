module

import QatlibQuantumCircuits.Papers.AdderWalk21.CyclicShift
import QatlibQuantumCircuits.Papers.ComplexBbr26.RotationSplit
import QatlibQuantumCircuits.Papers.EcrToffoli25.EchoMatrix
import QatlibQuantumCircuits.Papers.ParallelMul26.OverlapSum
import QatlibQuantumCircuits.Papers.ReadOpacity25.MemoryBlocks
import QatlibQuantumCircuits.Papers.StabQram26.AffineRows
import QatlibQuantumCircuits.Papers.SwapQueue21.FiniteCapacity
import QatlibQuantumCircuits.Papers.WindowCarry25.BlockCarry

open QatlibQuantumCircuits

example (n : ℕ) (c : Bool) (x : ZMod n) :
    AdderWalk21.shift n (!c) (AdderWalk21.shift n c x) = x :=
  AdderWalk21.reverse_shift n c x

example (l r : ℝ) (hl : 0 ≤ l) (hr : 0 ≤ r) :
    (l + r) * Real.cos (ComplexBbr26.angle l r / 2) ^ 2 = l ∧
      (l + r) * Real.sin (ComplexBbr26.angle l r / 2) ^ 2 = r :=
  ComplexBbr26.weighted_probabilities l r hl hr

example : EcrToffoli25.echo * EcrToffoli25.echo = 1 :=
  EcrToffoli25.echo_involution

example (shift overlap low high : ℕ) :
    low + 2 ^ shift * high =
      low % 2 ^ shift + 2 ^ shift * ((low / 2 ^ shift + high) % 2 ^ overlap) +
        2 ^ (shift + overlap) * ((low / 2 ^ shift + high) / 2 ^ overlap) :=
  ParallelMul26.merge_with_carry shift overlap low high

example {M : Type} [DecidableEq M] (memory : Finset M) (ρ : M → M → ℝ)
    (maps : List (M → M → ℝ →ₗ[ℝ] ℝ)) :
    ReadOpacity25.traceMemory memory (ReadOpacity25.evolve maps ρ) =
      ReadOpacity25.traceMemory memory (ReadOpacity25.evolve maps (ReadOpacity25.dephase ρ)) :=
  ReadOpacity25.accessible_dephasing memory maps ρ

example {I : Type} (address : I → ZMod 2) (row : List (Bool × I)) (target : ZMod 2) :
    StabQram26.loadRow address row target = target + StabQram26.rowValue address row :=
  StabQram26.loadRow_action address row target

example (capacity : ℕ) : SwapQueue21.fullWeight capacity 1 = 1 / ((capacity : ℝ) + 1) :=
  SwapQueue21.fullWeight_unit_load capacity

example (low within : List (Bool × Bool)) :
    (WindowCarry25.summarize (low ++ within)).apply false =
      Bool.xor (WindowCarry25.summarize within).gen
        ((WindowCarry25.summarize within).prop && (WindowCarry25.summarize low).apply false) :=
  WindowCarry25.merge_phase low within
