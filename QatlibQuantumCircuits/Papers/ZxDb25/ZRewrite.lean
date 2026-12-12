module

public import QatlibQuantumCircuits.Concepts.Zx.GreenSpider
public import Mathlib.Analysis.Complex.Exponential

/-! # Soundness of unary green-spider rewrites

Uotila, Yu and Zhao, arXiv:2511.13033v1, §II.C, Figs. 4–5.
These identities justify the unary insertion and fusion cases in tensor semantics.
-/

@[expose] public section

namespace QatlibQuantumCircuits.ZxDb25

open Zx Matrix

/-- A zero-phase unary spider can be removed inside any two matrix contexts. -/
theorem remove_identity {Input Output : Type*}
    (before : Matrix Bool Input ℂ) (after : Matrix Output Bool ℂ) :
    after * wire (Complex.exp 0) * before = after * before := by
  have identityMatrix : wire (Complex.exp 0) = (1 : Matrix Bool Bool ℂ) := by
    simp [wire]
  rw [identityMatrix, Matrix.mul_one]

/-- Two unary green spiders have the same semantics as the spider with
the sum of the two angles. -/
theorem fuse_phases (a b : ℂ) :
    wire (Complex.exp a) * wire (Complex.exp b) = wire (Complex.exp (a + b)) := by
  simp only [wire, Matrix.diagonal_mul_diagonal]
  congr 1
  funext bit
  cases bit <;> simp [Complex.exp_add]

end QatlibQuantumCircuits.ZxDb25
