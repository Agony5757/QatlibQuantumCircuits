module

import QatlibQuantumCircuits.Papers.AcousticQram19.ResonantTransfer
import QatlibQuantumCircuits.Papers.FaultTolerant19.SequentialCost
import QatlibQuantumCircuits.Papers.OriginalQram07.UniformDephasing
import QatlibQuantumCircuits.Papers.PhononRouter24.Interferometer
import QatlibQuantumCircuits.Papers.QmlReuse18.ReuseSeries
import QatlibQuantumCircuits.Papers.QrMitigation24.IdealFolding
import QatlibQuantumCircuits.Papers.RobustQram20.GoodBranches
import QatlibQuantumCircuits.Papers.UniversalQram25.CommutingCells

open QatlibQuantumCircuits
open scoped BigOperators

example : AcousticQram19.oneExcitation (Real.pi / 2) = (0, -Complex.I) :=
  AcousticQram19.swap_angle

example (n : ℕ) : 7 * FaultTolerant19.toffoliCount n = 21 * 2 ^ n - 28 :=
  FaultTolerant19.sequential_t_count n

example (k : ℕ) :
    (∑ _ : Fin (2 ^ k), ((1 : ℝ) / (2 : ℝ) ^ k) ^ 2) = ((1 : ℝ) / 2) ^ k :=
  OriginalQram07.uniform_sector_factor k

example (k x y : ℂ) (h : 2 * k ^ 2 = 1) :
    PhononRouter24.routed k true (x, y) = (y, x) :=
  PhononRouter24.shifted_exchange k x y h

example (r : ℝ) (h₀ : 0 ≤ r) (h₁ : r < 1) :
    (∑' n : ℕ, (1 - r) * ((n : ℝ) * r ^ n)) = r / (1 - r) :=
  QmlReuse18.stopping_mean r h₀ h₁

example {G : Type} [Group G] (u : G) (n : ℕ) : u * (u⁻¹ * u) ^ n = u :=
  QrMitigation24.global_fold u n

example (p : ℝ) (n : ℕ) : RobustQram20.expectedGood p n = p ^ n :=
  RobustQram20.expected_good_power p n

example {A W : Type} [DecidableEq A] [DecidableEq W]
    (a b : A) (j k : W) (s : UniversalQram25.Basis A W) :
    UniversalQram25.cell a j (UniversalQram25.cell b k s) =
      UniversalQram25.cell b k (UniversalQram25.cell a j s) :=
  UniversalQram25.cells_commute a b j k s
