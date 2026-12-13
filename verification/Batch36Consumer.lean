module

import QatlibQuantumCircuits.Papers.DesignRb21.IndependentCopies
import QatlibQuantumCircuits.Papers.RobustRb10.OrderedRemainder
import QatlibQuantumCircuits.Papers.FixedLength24.QuarterConjugation
import QatlibQuantumCircuits.Papers.MidMeasure24.OutcomeFourier
import QatlibQuantumCircuits.Papers.CxBias22.ErrorPartition
import QatlibQuantumCircuits.Papers.DynCorrRb19.SharedWalk
import QatlibQuantumCircuits.Papers.AtomRb15.DetunedReturn
import QatlibQuantumCircuits.Papers.DampingRb20.RateRelations

open QatlibQuantumCircuits
open scoped BigOperators Matrix

example {X : Type} [Fintype X] (p value : X → ℝ) (n : ℕ) :
    (∑ sample : Fin n → X, ∏ j, p (sample j) * value (sample j)) =
      (∑ x, p x * value x) ^ n :=
  DesignRb21.independent_copy_moment p value n

example {A : Type} [NormedRing A] (a b da db : A) :
    ‖(a + da) * (b + db) - (a * b + da * b + a * db)‖ ≤ ‖da‖ * ‖db‖ :=
  RobustRb10.ordered_remainder_norm a b da db

example (c s : ℂ) :
    FixedLength24.inverseQuarterX *
      Matrix.diagonal ![c - Complex.I * s, c + Complex.I * s] * FixedLength24.quarterX =
      (2 : ℂ) • (!![c, -s; s, c] : Matrix (Fin 2) (Fin 2) ℂ) :=
  FixedLength24.quarter_conjugation c s

example (u v : ℝ) : (u + v) - (u - v) = 2 * v :=
  MidMeasure24.binary_fourier_difference u v

example (d phase bitFlip : ℝ) (h : d + 1 ≠ 0) :
    1 - (d * (1 - phase - bitFlip) + 1) / (d + 1) =
      d / (d + 1) * (phase + bitFlip) :=
  CxBias22.fidelity_from_error_partition d phase bitFlip h

example {I V : Type} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (step : I → V) (e : ℝ) :
    ‖(∑ i, e • step i)‖ ^ 2 = e ^ 2 * ‖(∑ i, step i)‖ ^ 2 :=
  DynCorrRb19.shared_walk_squared_norm step e

example {n : ℕ} (h : 0 < n) :
    Real.sin ((Real.pi / 4) * Real.sqrt (1 + AtomRb15.detuning n ^ 2)) = 0 :=
  AtomRb15.quarter_transition_zero h

example (relax dephase time : ℝ) :
    Real.exp (-(relax / 2 + dephase) * time) =
      Real.exp (-(relax / 2) * time) * Real.exp (-dephase * time) :=
  DampingRb20.transverse_decay_factor relax dephase time
