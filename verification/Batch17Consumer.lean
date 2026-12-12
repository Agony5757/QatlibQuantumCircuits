module

import QatlibQuantumCircuits.Papers.ElementaryZx22.ElementaryRows
import QatlibQuantumCircuits.Papers.GenericZx18.ControlledState
import QatlibQuantumCircuits.Papers.GhzCoding12.GhzBasis
import QatlibQuantumCircuits.Papers.Manjushri26.ProjectionFingerprint
import QatlibQuantumCircuits.Papers.WorkingZx20.HadamardColor
import QatlibQuantumCircuits.Papers.YCalc18.RealEncoding
import QatlibQuantumCircuits.Papers.ZxCut25.CutSampling
import QatlibQuantumCircuits.Papers.ZxThesis23.QuditFusion

open QatlibQuantumCircuits Matrix
open scoped BigOperators

example {K R : Type*} [Fintype K] [DecidableEq K] [Semiring R] (first second : K → R) :
    ZxThesis23.fromLabel 0 second * ZxThesis23.toLabel 2 first =
      ZxThesis23.spider 2 0 (fun k => second k * first k) :=
  ZxThesis23.fuse_label 2 0 first second

example {M N O : Type*} [Fintype N] (left : Matrix M N ℂ) (right : Matrix N O ℂ) :
    YCalc18.encode (left * right) = YCalc18.encode left * YCalc18.encode right :=
  YCalc18.encode_mul left right

example {R V : Type*} [Ring R] (first second : V → R) (bit : Bool) (i : V) :
    GenericZx18.controlled (fun j => first j + second j) bit i =
      GenericZx18.controlled first bit i + GenericZx18.controlled second bit i -
        GenericZx18.controlled (fun _ : V => 0) bit i :=
  GenericZx18.controlled_sum first second bit i

example :
    WorkingZx20.hadamard * WorkingZx20.phaseFlip * WorkingZx20.hadamard = WorkingZx20.bitFlip :=
  WorkingZx20.hadamard_color_change

example {I J R : Type*} [Fintype I] [DecidableEq I] [Ring R]
    (target source : I) (different : target ≠ source) (scalar : R) (matrix : Matrix I J R) :
    ElementaryZx22.rowAdd target source (-scalar) * (ElementaryZx22.rowAdd target source scalar * matrix) = matrix :=
  ElementaryZx22.inverse_row_add target source different scalar matrix

example (s a b t c d : Bool) :
    (∑ label, GhzCoding12.normalizedGhz s a b label * GhzCoding12.normalizedGhz t c d label) =
      if (s, a, b) = (t, c, d) then 1 else 0 :=
  GhzCoding12.ghz_inner_normalized s a b t c d

example {Q : Type*} [Fintype Q] (circuit projection : Matrix Q Q ℂ) (phase : ℂ)
    (unit : Complex.normSq phase = 1) :
    Manjushri26.fingerprint (phase • circuit) projection = Manjushri26.fingerprint circuit projection :=
  Manjushri26.fingerprint_mul_phase circuit projection phase unit

example {I J : Type*} [Fintype I] [Fintype J] (weights : I → ℝ) (other : J → ℝ) :
    ZxCut25.cutNorm (fun p : I × J => weights p.1 * other p.2) =
      ZxCut25.cutNorm weights * ZxCut25.cutNorm other :=
  ZxCut25.independent_cut_norm weights other
