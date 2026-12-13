module

import QatlibQuantumCircuits.Papers.CompactRb21.NearbyPowers
import QatlibQuantumCircuits.Papers.RandomCircuit23.LocalFrameFactor
import QatlibQuantumCircuits.Papers.ProcessRb23.MemoryBond
import QatlibQuantumCircuits.Papers.RbStats19.PowerBias
import QatlibQuantumCircuits.Papers.RbLimits13.MeanComposition
import QatlibQuantumCircuits.Papers.DirectRb19.PauliIncidence
import QatlibQuantumCircuits.Papers.QutritCtl21.SwappedReadout
import QatlibQuantumCircuits.Papers.UnivQudit24.QutritPhaseOrder

open QatlibQuantumCircuits
open scoped BigOperators

example {A : Type} [NormedRing A] [NormOneClass A] (I R : A)
    (hi : ‖I‖ ≤ 1) (hr : ‖R‖ ≤ 1) (n : ℕ) :
    ‖R ^ n - I ^ n‖ ≤ (n : ℝ) * ‖R - I‖ :=
  CompactRb21.contraction_powers_distance I R hi hr n

example {I : Type} [Fintype I] (trivial : I → Bool) (r : ℝ) :
    (∏ i, if trivial i then 1 else r) = r ^ (Finset.univ.filter fun i => trivial i = false).card :=
  RandomCircuit23.local_frame_factor trivial r

example {L M R : Type} [Fintype L] [Fintype M] [Fintype R]
    (a : Matrix L M ℂ) (b : Matrix M R ℂ) :
    (a * b).rank ≤ Fintype.card M :=
  ProcessRb23.memory_bond_rank a b

example {I : Type} [Fintype I] (w z : I → ℝ) (c : ℝ)
    (h₁ : ∑ i, w i = 1) (h₀ : ∑ i, w i * z i = 0) :
    (∑ i, w i * (c + z i) ^ 2) = c ^ 2 + ∑ i, w i * z i ^ 2 :=
  RbStats19.square_power_bias w z c h₁ h₀

example {I A : Type} [Fintype I] [Ring A] [Algebra ℝ A]
    (w : I → ℝ) (a b : I → A) (h : ∑ i, w i = 1) :
    (∑ i, w i • (a i * b i)) - ((∑ i, w i • a i) * ∑ i, w i • b i) =
      ∑ i, w i • ((a i - ∑ j, w j • a j) * (b i - ∑ j, w j • b j)) :=
  RbLimits13.two_gate_mean_correction w a b h

example (d : ℝ) (h₁ : d ≠ 1) (h₂ : d ≠ -1) :
    (d - 1) / (d ^ 2 - 1) = 1 / (d + 1) :=
  DirectRb19.eigenstate_fraction d h₁ h₂

example (a b c p q r : ℝ) :
    (b * p + a * q + c * r) - (a * p + b * q + c * r) = (b - a) * (p - q) :=
  QutritCtl21.first_voltage_difference a b c p q r

example {ω : ℂ} (h : IsPrimitiveRoot ω 9) (n : ℕ) :
    UnivQudit24.qutritT ω ^ n = 1 ↔ 9 ∣ n :=
  UnivQudit24.qutrit_t_power_iff h n
