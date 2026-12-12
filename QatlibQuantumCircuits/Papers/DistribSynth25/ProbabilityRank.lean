module

public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.Tactic.Ring

/-! # Rank of joint outcome probabilities

The distributed unitary synthesis study arXiv:2511.04250v2, Appendix C,
expands the probabilities of a state with a bounded Schmidt decomposition
into pair-indexed terms. The matrices here encode outcome amplitudes.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DistribSynth25

open scoped BigOperators ComplexConjugate
open Matrix

/-- The probability of each pair of outcomes, given its complex amplitude. -/
def probabilities {X Y K : Type*} [Fintype K]
    (left : Matrix X K ℂ) (right : Matrix K Y ℂ) : Matrix X Y ℝ :=
  fun x y => Complex.normSq ((left * right) x y)

private def pairLeft {X K : Type*} (left : Matrix X K ℂ) : Matrix X (K × K) ℂ :=
  fun x k => conj (left x k.1) * left x k.2

private def pairRight {K Y : Type*} (right : Matrix K Y ℂ) : Matrix (K × K) Y ℂ :=
  fun k y => conj (right k.1 y) * right k.2 y

private theorem probability_factor {X Y K : Type*} [Fintype K]
    (left : Matrix X K ℂ) (right : Matrix K Y ℂ) :
    (probabilities left right).map Complex.ofReal = pairLeft left * pairRight right := by
  ext x y
  change (Complex.normSq (∑ k, left x k * right k y) : ℂ) =
    ∑ k : K × K, (conj (left x k.1) * left x k.2) * (conj (right k.1 y) * right k.2 y)
  rw [Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul, Fintype.sum_prod_type]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul]
  ring

private theorem real_matrix_rank_le_complex {X Y : Type*} [Fintype X] [Fintype Y]
    (matrix : Matrix X Y ℝ) :
    matrix.rank ≤ (matrix.map Complex.ofReal).rank := by
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  let realSpan := Submodule.span ℝ (Set.range matrix.col)
  let complexSpan := Submodule.span ℂ (Set.range (matrix.map Complex.ofReal).col)
  let basis := Module.finBasis ℝ realSpan
  let mapped : Fin (Module.finrank ℝ realSpan) → X → ℂ :=
    fun i => algebraMap ℝ ℂ ∘ ((basis i : realSpan) : X → ℝ)
  have realIndependent : LinearIndependent ℝ (fun i => ((basis i : realSpan) : X → ℝ)) :=
    basis.linearIndependent.map' realSpan.subtype (Submodule.ker_subtype realSpan)
  have complexIndependent : LinearIndependent ℂ mapped :=
    linearIndependent_algebraMap_comp_iff.mpr realIndependent
  have contained (v : X → ℝ) (hv : v ∈ realSpan) :
      algebraMap ℝ ℂ ∘ v ∈ complexSpan := by
    refine Submodule.span_induction (fun _ ⟨j, hj⟩ => ?_)
      (by simp)
      (fun u v _ _ hu hv => ?_) (fun r v _ hv => ?_) hv
    · rw [← hj]
      exact Submodule.subset_span ⟨j, rfl⟩
    · simpa only [Function.comp_def, Pi.add_apply, map_add, ← Pi.add_def] using
        complexSpan.add_mem hu hv
    · have eq : algebraMap ℝ ℂ ∘ (r • v) = algebraMap ℝ ℂ r • (algebraMap ℝ ℂ ∘ v) := by
        funext x
        simp [Function.comp_def, smul_eq_mul]
      exact eq.symm ▸ complexSpan.smul_mem (algebraMap ℝ ℂ r) hv
  let lifted (i : Fin (Module.finrank ℝ realSpan)) : complexSpan :=
    ⟨mapped i, contained _ (basis i).property⟩
  have hLifted : LinearIndependent ℂ lifted :=
    LinearIndependent.of_comp complexSpan.subtype complexIndependent
  simpa using hLifted.fintype_card_le_finrank

/-- A factorization of the amplitudes through a finite set of Schmidt
labels gives a joint probability matrix of real rank at most the
square of the number of those labels. -/
theorem probability_rank_le {X Y K : Type*} [Fintype X] [Fintype Y] [Fintype K]
    (left : Matrix X K ℂ) (right : Matrix K Y ℂ) :
    (probabilities left right).rank ≤ Fintype.card K ^ 2 := by
  classical
  have realBound := real_matrix_rank_le_complex (probabilities left right)
  rw [probability_factor] at realBound
  have bound := (Matrix.rank_mul_le_left (pairLeft left) (pairRight right)).trans
    (Matrix.rank_le_card_width (pairLeft left))
  simpa [Fintype.card_prod, pow_two] using realBound.trans bound

/-- If an independent Schmidt-rank argument bounds the label count by
`2 ^ exchanged`, then the probability rank is at most `2 ^ (2 * exchanged)`. -/
theorem probability_rank_le_of_schmidt_bound {X Y K : Type*}
    [Fintype X] [Fintype Y] [Fintype K]
    (left : Matrix X K ℂ) (right : Matrix K Y ℂ) (exchanged : ℕ)
    (labels : Fintype.card K ≤ 2 ^ exchanged) :
    (probabilities left right).rank ≤ 2 ^ (2 * exchanged) := by
  calc
    _ ≤ Fintype.card K ^ 2 := probability_rank_le left right
    _ ≤ (2 ^ exchanged) ^ 2 := Nat.pow_le_pow_left labels 2
    _ = _ := by rw [← pow_mul, Nat.mul_comm exchanged 2]

end QatlibQuantumCircuits.DistribSynth25
