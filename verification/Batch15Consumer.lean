module

import QatlibQuantumCircuits.Papers.AdvEquiv21.UnitaryMiter
import QatlibQuantumCircuits.Papers.CliffordZx18.EighthRootReduction
import QatlibQuantumCircuits.Papers.GraphZx20.LocalComplement
import QatlibQuantumCircuits.Papers.LevelCompact08.IdentityTemplate
import QatlibQuantumCircuits.Papers.MinStabZx20.PhasePeriodicity
import QatlibQuantumCircuits.Papers.ModelCount24.PauliCentralizer
import QatlibQuantumCircuits.Papers.NoisyEquiv21.KrausTrace
import QatlibQuantumCircuits.Papers.SpinZx26.Symmetrizer

open QatlibQuantumCircuits Matrix
open scoped BigOperators

example (angle : ℝ) :
    Zx.green 1 2 (Complex.exp (((angle + 2 * Real.pi : ℝ) : ℂ) * Complex.I)) =
      Zx.green 1 2 (Complex.exp ((angle : ℂ) * Complex.I)) :=
  MinStabZx20.green_periodic 1 2 angle

example (n : ℕ) : CliffordZx18.omega ^ n =
    (-1 : ℂ) ^ (n / 4) * CliffordZx18.omega ^ (n % 4) :=
  CliffordZx18.omega_pow_reduce n

example {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
    [Invertible (Fintype.card G : ℂ)] (act : Representation ℂ G V) :
    act.averageMap.comp act.averageMap = act.averageMap :=
  SpinZx26.symmetrizer_idempotent act

example {V : Type*} (graph : SimpleGraph V) (u v : V) :
    GraphZx20.pivot (GraphZx20.pivot graph u v) u v = graph :=
  GraphZx20.pivot_involutive graph u v

example {G : Type*} [Group G] (front back : List G) (identityWord : (front ++ back).prod = 1) :
    (back ++ front).prod = 1 :=
  LevelCompact08.rotate_identity_template front back identityWord

example {Q : Type*} [Fintype Q] [DecidableEq Q] (actual reference : Matrix Q Q ℂ)
    (rightInv : reference * referenceᴴ = 1) (leftInv : referenceᴴ * reference = 1) (phase : ℂ) :
    referenceᴴ * actual = phase • (1 : Matrix Q Q ℂ) ↔ actual = phase • reference :=
  AdvEquiv21.adjoint_miter_iff actual reference rightInv leftInv phase

example {Q K : Type*} [Fintype Q] [DecidableEq Q] [Fintype K] (relative : K → Matrix Q Q ℂ) :
    (∑ k, Complex.normSq (NoisyEquiv21.bellOverlap (relative k))) =
      (∑ k, Complex.normSq (relative k).trace) / (Fintype.card Q : ℝ) ^ 2 :=
  NoisyEquiv21.fidelity_eq_trace_sum relative

example {Wire : Type*} [DecidableEq Wire] [Fintype Wire]
    (actual reference : Matrix (Wire → Bool) (Wire → Bool) ℂ)
    (actualUnitary : actualᴴ * actual = 1) (referenceLeft : referenceᴴ * reference = 1)
    (referenceRight : reference * referenceᴴ = 1)
    (xSame : ∀ i, actual * ModelCount24.xGate i * actualᴴ = reference * ModelCount24.xGate i * referenceᴴ)
    (zSame : ∀ i, actual * ModelCount24.zGate i * actualᴴ = reference * ModelCount24.zGate i * referenceᴴ) :
    ∃ phase : ℂ, Complex.normSq phase = 1 ∧ actual = phase • reference :=
  (ModelCount24.phase_equiv_iff_pauli_conjugates actual reference actualUnitary
    referenceLeft referenceRight).2 ⟨xSame, zSame⟩
