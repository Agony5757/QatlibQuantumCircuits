module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.LinearCombination

/-! # Binary routing from a two-beam-splitter interferometer

arXiv:2411.00719v2, Fig. 1(b) and its relative phase description.
-/

@[expose] public section

namespace QatlibQuantumCircuits.PhononRouter24

/-- Real-phase beam splitter in the two-port convention of the source. -/
def split (scale : ℂ) (v : ℂ × ℂ) : ℂ × ℂ :=
  (scale * (-v.1 + v.2), scale * (v.1 + v.2))

/-- Apply a path-selective sign between two identical splitters. -/
def routed (scale : ℂ) (control : Bool) (v : ℂ × ℂ) : ℂ × ℂ :=
  let w := split scale v
  split scale (if control then -w.1 else w.1, w.2)

/-- With no phase shift the normalized splitter pair is the identity. -/
theorem unshifted_identity (k x y : ℂ) (h : 2 * k ^ 2 = 1) :
    routed k false (x, y) = (x, y) := by
  simp only [routed, split, Bool.false_eq_true, ite_false, Prod.mk.injEq]
  constructor
  · linear_combination x * h
  · linear_combination y * h

/-- Flipping the left internal path exchanges the two output ports.
-/
theorem shifted_exchange (k x y : ℂ) (h : 2 * k ^ 2 = 1) :
    routed k true (x, y) = (y, x) := by
  simp only [routed, split, ite_true, Prod.mk.injEq]
  constructor
  · linear_combination y * h
  · linear_combination x * h

end QatlibQuantumCircuits.PhononRouter24
