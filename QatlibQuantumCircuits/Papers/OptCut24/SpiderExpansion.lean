module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import QatlibQuantumCircuits.Concepts.Zx.GreenSpider

/-! # Cutting a green spider into its two basis branches

Sutcliffe and Kissinger, arXiv:2403.10964v2, §3.1.
-/

@[expose] public section

namespace QatlibQuantumCircuits.OptCut24

/-- The rank-one matrix contribution for a basis choice at the cut spider. -/
def branch (n m : ℕ) (phase : ℂ) (bit : Bool) : Matrix (Fin m → Bool) (Fin n → Bool) ℂ :=
  (if bit then phase else 1) • Matrix.vecMulVec (Zx.uniform bit) (Zx.uniform bit)

/-- Every spider, including the case of no legs, is the sum of the two exact cut branches. -/
theorem spider_cut (n m : ℕ) (phase : ℂ) :
    Zx.green n m phase = branch n m phase false + branch n m phase true := by
  ext row col
  simp [Zx.green, branch, Matrix.vecMulVec, smul_eq_mul]

/-- Contracting against a linear environment preserves the exact two-branch expansion. -/
theorem contract_spider_cut (n m : ℕ) (phase : ℂ)
    (contract : Matrix (Fin m → Bool) (Fin n → Bool) ℂ →ₗ[ℂ] ℂ) :
    contract (Zx.green n m phase) =
      contract (branch n m phase false) + contract (branch n m phase true) := by
  rw [spider_cut, map_add]

end QatlibQuantumCircuits.OptCut24
