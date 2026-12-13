module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring

/-! The value represented by windowed product-addition lookups. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

@[expose] public section

namespace QatlibQuantumCircuits.WindowArith19

/-- Interpret the input windows as least-significant-first base-radix digits. -/
def wordValue (radix : ℕ) : List ℕ → ℕ
  | [] => 0
  | digit :: rest => digit + radix * wordValue radix rest

/-- Add the precomputed product for each window at its own weight. -/
def addWindows (radix : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], _, target => target
  | digit :: rest, weight, target =>
    addWindows radix rest (weight * radix) (target + weight * digit)

/-- The list of weighted additions adds precisely the multiplier times the decoded digit word
to an arbitrary target. -/
theorem addWindows_exact (radix : ℕ) (windows : List ℕ) (multiplier target : ℕ) :
    addWindows radix windows multiplier target = target + multiplier * wordValue radix windows := by
  induction windows generalizing multiplier target with
  | nil => simp [addWindows, wordValue]
  | cons digit rest ih =>
    simp only [addWindows, wordValue, ih]
    ring

/-- In a binary word of fixed width the final wrapped result is the modular product sum. -/
theorem addWindows_modular (bits width : ℕ) (windows : List ℕ) (multiplier target : ℕ) :
    addWindows (2 ^ width) windows multiplier target % 2 ^ bits =
      (target + multiplier * wordValue (2 ^ width) windows) % 2 ^ bits := by
  rw [addWindows_exact]

end QatlibQuantumCircuits.WindowArith19
