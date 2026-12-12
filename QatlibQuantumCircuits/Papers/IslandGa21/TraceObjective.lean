module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! # The trace fidelity objective

Miranda, Balbi and Costa, arXiv:2106.03115v2, §III, Eq. (1) and the depth preference.
The absolute trace uses the finite-dimensional matrix in the computational basis.
-/

@[expose] public section

namespace QatlibQuantumCircuits.IslandGa21

open Matrix

/-- Trace fidelity of the achieved circuit and its target. -/
noncomputable def traceFidelity (qubits : ℕ)
    (actual target : Matrix (Fin (2 ^ qubits)) (Fin (2 ^ qubits)) ℂ) : ℝ :=
  ‖trace (actualᴴ * target)‖ / (2 : ℝ) ^ qubits

/-- An exact match has trace fidelity one when the target is unitary. -/
theorem traceFidelity_exact (qubits : ℕ)
    (target : Matrix (Fin (2 ^ qubits)) (Fin (2 ^ qubits)) ℂ)
    (unitary : targetᴴ * target = 1) : traceFidelity qubits target target = 1 := by
  unfold traceFidelity
  rw [unitary, trace_one, Fintype.card_fin]
  push_cast
  have twoNorm : ‖(2 : ℂ)‖ = 2 := Complex.norm_natCast 2
  rw [Complex.norm_pow, twoNorm, div_self (by positivity)]

/-- The paper's equality-of-fidelity tie rule selects the smaller depth. -/
def preferred (firstFidelity secondFidelity : ℝ) (firstDepth secondDepth : ℕ) : Prop :=
  secondFidelity < firstFidelity ∨ (firstFidelity = secondFidelity ∧ firstDepth < secondDepth)

/-- At the same fidelity, preference is strict comparison of circuit depth. -/
theorem preferred_tie_iff (fidelity : ℝ) (firstDepth secondDepth : ℕ) :
    preferred fidelity fidelity firstDepth secondDepth ↔ firstDepth < secondDepth := by
  simp [preferred]

end QatlibQuantumCircuits.IslandGa21
