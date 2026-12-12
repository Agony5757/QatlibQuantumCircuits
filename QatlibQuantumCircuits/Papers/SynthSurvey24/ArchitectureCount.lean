module

public import Mathlib.Data.Fintype.BigOperators

/-! # Size of the unfiltered architecture search space

The synthesis and compilation survey arXiv:2407.00736v2, §III.A and Eq. (4),
models a candidate architecture as a matrix of independent gate choices.
-/

@[expose] public section

namespace QatlibQuantumCircuits.SynthSurvey24

/-- A gate choice for every qubit and layer gives exactly the search-space
cardinality stated for the survey's unfiltered model. -/
theorem architecture_card {Gate : Type*} [Fintype Gate] (qubits layers : ℕ) :
    Fintype.card (Fin qubits → Fin layers → Gate) =
      Fintype.card Gate ^ (qubits * layers) := by
  simp [← pow_mul, Nat.mul_comm]

end QatlibQuantumCircuits.SynthSurvey24
