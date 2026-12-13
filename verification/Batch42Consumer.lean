module

import QatlibQuantumCircuits.Papers.ArithSurvey24.QftPairCost
import QatlibQuantumCircuits.Papers.CuccaroRipple04.MajorityCleanup
import QatlibQuantumCircuits.Papers.ExponentMul23.PairProducts
import QatlibQuantumCircuits.Papers.NisqQcla21.TCountDifference
import QatlibQuantumCircuits.Papers.QramArch08.RouterCounts
import QatlibQuantumCircuits.Papers.SpinPhotQram21.TwoLevelWait
import QatlibQuantumCircuits.Papers.VirtualQram23.PagedAddresses
import QatlibQuantumCircuits.Papers.WalkQram20.LocalChirality

open QatlibQuantumCircuits
open scoped BigOperators

example (n : ℕ) :
    ArithSurvey24.phaseCount n + ArithSurvey24.phaseCount n = n * (n - 1) :=
  ArithSurvey24.two_block_phase_count n

example (cin b a : Bool) :
    CuccaroRipple04.umaGate (CuccaroRipple04.majGate cin b a) =
      (cin, Bool.xor (Bool.xor a b) cin, a) :=
  CuccaroRipple04.uma_restores_and_adds cin b a

example (a b : Finset ℕ) :
    (∑ i ∈ a, (2 : ℕ) ^ i) * (∑ j ∈ b, (2 : ℕ) ^ j) =
      ∑ i ∈ a, ∑ j ∈ b, (2 : ℕ) ^ (i + j) :=
  ExponentMul23.exponent_product a b

example (n w l : ℤ) :
    NisqQcla21.earlier n w l - NisqQcla21.proposed n w l = 10 * n - 7 * (w + l) :=
  NisqQcla21.t_count_difference n w l

example (n : ℕ) : QramArch08.routers n + 1 = 2 ^ n :=
  QramArch08.installed_count n

example (p q t u r wait : ℝ) (h : p * q ≠ 0) :
    wait = SpinPhotQram21.restart p q t u r wait ↔
      wait = (t + p * u + (1 - p * q) * r) / (p * q) :=
  SpinPhotQram21.wait_closed_form p q t u r wait h

example (size page offset : ℕ) (h : offset < size) :
    VirtualQram23.splitAddress size (size * page + offset) = (page, offset) :=
  VirtualQram23.decode_page_offset size page offset h

example (s : WalkQram20.Node × Bool) : WalkQram20.step (WalkQram20.step s) = s :=
  WalkQram20.step_involutive s
