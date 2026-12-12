module

import QatlibQuantumCircuits.Papers.CliffordCoeff18.CliffordCoefficient
import QatlibQuantumCircuits.Papers.MixedZx25.MixedDimensions
import QatlibQuantumCircuits.Papers.RandomStimuli20.StimulusCount
import QatlibQuantumCircuits.Papers.ScaleOracle21.FunctionArrow
import QatlibQuantumCircuits.Papers.SurgeryZx20.SmoothSurgery
import QatlibQuantumCircuits.Papers.TCount20.PhaseGadget
import QatlibQuantumCircuits.Papers.ZxDerivative24.CompositionDerivative
import QatlibQuantumCircuits.Papers.ZxExtraction22.CountAmplitudes

open QatlibQuantumCircuits Matrix

example {R : Type*} [Semiring R] (a b : ℕ → R) :
    MixedZx25.unary 2 3 b * MixedZx25.unary 4 2 a =
      MixedZx25.unary 4 3 (fun k => if k < 2 then b k * a k else 0) :=
  MixedZx25.mixed_unary_fusion 4 2 3 a b

example : CliffordZx18.omega ∈ CliffordCoeff18.coefficientRing :=
  CliffordCoeff18.omega_mem_coefficients

example {Label : Type*} [Fintype Label] [DecidableEq Label]
    (parity : Label → Bool) (a b : ℝ) :
    TCount20.gadget parity a * TCount20.gadget parity b = TCount20.gadget parity (a + b) :=
  TCount20.fuse_gadgets parity a b

example : SurgeryZx20.smoothSplitᴴ * SurgeryZx20.smoothSplit = 1 :=
  SurgeryZx20.merge_after_split

example {I J K : Type*} [Fintype J] (a : ℝ → Matrix I J ℂ) (b : ℝ → Matrix J K ℂ)
    (da : Matrix I J ℂ) (db : Matrix J K ℂ) (point : ℝ)
    (ha : ∀ i j, HasDerivAt (fun t => a t i j) (da i j) point)
    (hb : ∀ j k, HasDerivAt (fun t => b t j k) (db j k) point) (i : I) (k : K) :
    HasDerivAt (fun t => (a t * b t) i k) ((da * b point + a point * db) i k) point :=
  ZxDerivative24.composition_hasDerivAt a b da db point ha hb i k

example {I O : Type*} [Fintype O] [DecidableEq I] [DecidableEq O] (f : I → O) :
    Function.Injective f ↔ (ScaleOracle21.arrow f)ᵀ * ScaleOracle21.arrow f = 1 :=
  ScaleOracle21.injective_iff_arrow_left_inverse f

example (rate : ℝ) (nonnegative : 0 ≤ rate) (atMostOne : rate ≤ 1) :
    1 - (1 - rate) ^ (2 : ℕ) ≤ 1 - (1 - rate) ^ (3 : ℕ) :=
  RandomStimuli20.detection_monotone rate nonnegative atMostOne (by decide)

example (a b : ℝ) (same : ZxExtraction22.normalizedCounts a = ZxExtraction22.normalizedCounts b) :
    a = b :=
  ZxExtraction22.normalizedCounts_injective same
