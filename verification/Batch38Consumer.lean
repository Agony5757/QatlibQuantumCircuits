module

import QatlibQuantumCircuits.Papers.CircuitReuse24.VarianceOptimum
import QatlibQuantumCircuits.Papers.DynamicRb24.IdealReset
import QatlibQuantumCircuits.Papers.GeneralRb20.ScalarModes
import QatlibQuantumCircuits.Papers.HermPhase22.RadialCorrection
import QatlibQuantumCircuits.Papers.HwRc24.VirtualPhase
import QatlibQuantumCircuits.Papers.MultiQubitRb12.InterleavedRate
import QatlibQuantumCircuits.Papers.NistGates18.DepthRecurrence
import QatlibQuantumCircuits.Papers.SmallPauli18.SignCancellation

open QatlibQuantumCircuits
open scoped BigOperators

example (α β Y Z T R : ℝ) (ha : 0 < α) (hb : 0 < β) (hY : 0 < Y)
    (hZ : 0 < Z) (hT : 0 < T) (hR : 0 < R) :
    CircuitReuse24.reuseVariance α β Y Z T (Real.sqrt (α * Y / (β * Z))) ≤
      CircuitReuse24.reuseVariance α β Y Z T R :=
  CircuitReuse24.square_root_minimizes α β Y Z T R ha hb hY hZ hT hR

example (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    DynamicRb24.reset (DynamicRb24.reset ρ) = DynamicRb24.reset ρ :=
  (DynamicRb24.reset_trace_idempotent ρ).2

example (a b p q : ℂ) (n : ℕ) :
    GeneralRb20.signal a b p q (n + 1) - q * GeneralRb20.signal a b p q n =
      (p - q) * a * p ^ n :=
  GeneralRb20.isolate_first_mode a b p q n

example (z c : ℂ) (h : star c = c) (hp : 0 < 1 + c.re) :
    Complex.arg (z + z * c) = Complex.arg z :=
  HermPhase22.positive_radial_correction z c h hp

example (φ : ℝ) : Real.cos (HwRc24.frameAngle true false φ) = -Real.cos φ :=
  (HwRc24.frame_coordinates true false φ).1

example (r g t : ℝ) (h : 1 - 4 * t / 3 = (1 - 4 * r / 3) * (1 - 4 * g / 3))
    (hr : 1 - 4 * r / 3 ≠ 0) :
    (3 / 4) * (1 - (1 - 4 * t / 3) / (1 - 4 * r / 3)) = g :=
  MultiQubitRb12.recover_gate r g t h hr

example (p : ℝ) (n : ℕ) :
    (NistGates18.nistStep p p p)^[n] (1, 1, 1) = (p ^ n, p ^ n, p ^ n) :=
  NistGates18.isotropic_depth p n

example {W : Type} [Fintype W] (e : W ≃ W) (w s : W → ℝ)
    (hw : ∀ x, w (e x) = w x) (hs : ∀ x, s (e x) = -s x) :
    ∑ x, w x * s x = 0 :=
  SmallPauli18.weighted_sign_cancels e w s hw hs
