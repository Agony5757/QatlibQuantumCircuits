module

import QatlibQuantumCircuits.Papers.AncillaFree25.SpectralGap
import QatlibQuantumCircuits.Papers.CliffCost20.CatalystCost
import QatlibQuantumCircuits.Papers.DiffusionTok23.SignedToken
import QatlibQuantumCircuits.Papers.DynamicAz25.BranchCorrection
import QatlibQuantumCircuits.Papers.ExactMulti12.FirstColumn
import QatlibQuantumCircuits.Papers.GlobalGate25.CommutingCnot
import QatlibQuantumCircuits.Papers.SelingerApprox.TwistedNorm
import QatlibQuantumCircuits.Papers.SpinCoupling13.PulseDuration

open QatlibQuantumCircuits
open scoped Matrix

example (U : Matrix (Option (Fin 3)) (Option (Fin 3)) ℂ) (hu : Uᴴ * U = 1)
    (first : U none none = 1) (zeros : ∀ i, U (some i) none = 0) :
    U none (some 2) = 0 :=
  ExactMulti12.first_row_zero U hu first zeros 2

private def firstCnot : BinaryCircuit.Cnot (Fin 3) := ⟨0, 1, by decide⟩
private def secondCnot : BinaryCircuit.Cnot (Fin 3) := ⟨0, 2, by decide⟩

example : firstCnot.parity * secondCnot.parity = secondCnot.parity * firstCnot.parity :=
  GlobalGate25.commute_disjoint_roles firstCnot secondCnot (by decide) (by decide)

example (α : ℝ) : SpinCoupling13.pulseTime (-α) = SpinCoupling13.pulseTime α :=
  SpinCoupling13.pulseTime_neg α

example (p q : ℂ) (hp : Complex.normSq p = 1) (hq : Complex.normSq q = 1) :
    Complex.normSq (p - q) / 4 + Complex.normSq (p + q) / 4 = 1 := by
  rw [AncillaFree25.chord_trace_complement p q hp hq, sub_add_cancel]

example (t v : Fin 3 → ℝ) :
    |(-t) ⬝ᵥ v| = |t ⬝ᵥ v| :=
  (DiffusionTok23.opposite_scores t v).2

example : CliffCost20.stateCost 4 = 9 := by
  norm_num [CliffCost20.stateCost_formula]

example (a b c d : ℤ) :
    ((32 - a ^ 2 - 2 * b ^ 2 - c ^ 2 - 2 * d ^ 2 : ℤ) : ZMod 2) =
      ((a + c : ℤ) : ZMod 2) :=
  SelingerApprox.rational_parity 32 a b c d (by decide)

example (U V : Matrix (Fin 2) (Fin 2) ℂ) (hu : Uᴴ * U = 1) :
    (V * Uᴴ) * U = V :=
  DynamicAz25.after_branch U V hu
