module

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Tactic.Ring

/-! # Two scalar modes in randomized benchmarking signals

Helsen and collaborators, arXiv:2010.07974v2, §§VI–VIII.
-/

@[expose] public section

namespace QatlibQuantumCircuits.GeneralRb20

/-- The scalar specialization of a signal with two transfer modes. -/
def signal {R : Type*} [CommRing R] (a b p q : R) (n : ℕ) : R :=
  a * p ^ n + b * q ^ n

/-- The polynomial with the two rates as roots gives an exact recurrence
at every depth, including when rates coincide. -/
theorem two_mode_recurrence {R : Type*} [CommRing R] (a b p q : R) (n : ℕ) :
    signal a b p q (n + 2) =
      (p + q) * signal a b p q (n + 1) - p * q * signal a b p q n := by
  simp only [signal, pow_succ]
  ring

/-- A constant rate filter set to the second rate leaves only the first mode. -/
theorem isolate_first_mode {R : Type*} [CommRing R] (a b p q : R) (n : ℕ) :
    signal a b p q (n + 1) - q * signal a b p q n =
      (p - q) * a * p ^ n := by
  simp only [signal, pow_succ]
  ring

end QatlibQuantumCircuits.GeneralRb20
