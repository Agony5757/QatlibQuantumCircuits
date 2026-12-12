module

public import Mathlib.Data.Nat.Choose.Sum

/-! # Number of nonlinear monomials in the Toffoli construction

The few-T synthesis study arXiv:2509.25702v1, §2, Lemma 2.2.
The degree-zero and degree-one monomials do not require new Toffoli gates
in the paper's counting model.
-/

@[expose] public section

open scoped BigOperators

namespace QatlibQuantumCircuits.FewerT25

/-- In the source's monomial schedule, the number of degree-at-least-two
supports is exactly the total subset count minus the constant and singletons. -/
theorem nonlinear_monomial_count (qubits : ℕ) :
    (∑ degree ∈ Finset.Ico 2 (qubits + 1), qubits.choose degree) =
      2 ^ qubits - qubits - 1 := by
  cases qubits with
  | zero => simp
  | succ n =>
      have total := Nat.sum_range_choose (n + 1)
      rw [← Finset.sum_range_add_sum_Ico (fun degree => (n + 1).choose degree)
        (show 2 ≤ (n + 1) + 1 by omega)] at total
      have lower : (∑ degree ∈ Finset.range 2, (n + 1).choose degree) = 1 + (n + 1) := by
        simp [Finset.sum_range_succ]
      rw [lower] at total
      omega

end QatlibQuantumCircuits.FewerT25
