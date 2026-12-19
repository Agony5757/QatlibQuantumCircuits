module

public import QatlibQuantumCircuits.Papers.GreedyCnot22.Asymptotic
public import QatlibQuantumCircuits.Papers.GreedyCnot22.CompiledReverse

/-!
# Meaning and cost of the words produced by the selectors

Goubault de Brugière et al., arXiv:2201.06508v1, Algorithms 1 and 2
and §4. A direct pass produces an exact operator. The two-factor bound
counts the output permutation as a classical change of wire names.
-/

@[expose] public section

open scoped Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.CircuitLang.QueryWords (Denote)
open Qatlib.Concepts.CostModels.Reflection

namespace QatlibQuantumCircuits.GreedyCnot22

open BinaryCircuit GraphCnot23

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) (ZMod 2)}

/-- Both triangular selectors terminate and their compiled words agree
on arbitrary superpositions. Counts are for the actual returned lists. -/
theorem compiled_triangular (lower : Lower A) :
    ∃ ops gs, Trace A ops ∧ FastRun 0 A gs 0 1 ∧
      Denote 1 (compile (eliminationWord ops).reverse) = Denote 1 (compile gs.reverse) ∧
      (∀ r : Reg n, Run 1 (compile (eliminationWord ops).reverse) (Ket r) =
        Ket (decode (A *ᵥ encode r))) ∧
      GateCount (compile (eliminationWord ops).reverse) = ops.length ∧
      GateCount (compile gs.reverse) = gs.length := by
  obtain ⟨ops, tr⟩ := trace_exists lower
  obtain ⟨gs, fast, eq⟩ := fast_triangular lower
  obtain ⟨action, _, _, count, _⟩ := execute_reverse _ _ tr.correct.1
  refine ⟨ops, gs, tr, fast, denote_eq (tr.correct.2.trans eq.symm), action, ?_, ?_⟩
  · simpa only [eliminationWord, List.length_map] using count
  · simpa using (resources gs.reverse).2.2.1

/-- The pivot-adjusted algorithm implements the original operator with
no output relabelling. Both parts use only the n input wires. -/
theorem compiled_general (inv : IsUnit A) :
    ∃ gs e U us, FastRun 0 A gs e U ∧ e ≤ n ∧ FastRun 0 Uᵀ us 0 1 ∧
      let ws := us.map dual ++ gs.reverse
      (∀ r : Reg n, Run 1 (compile ws) (Ket r) = Ket (decode (A *ᵥ encode r))) ∧
      IsUnitaryCircuit (compile ws) ∧ QueryCount (compile ws) = 0 ∧
        GateCount (compile ws) = us.length + gs.length ∧
        count pair (gates ws) = us.length + gs.length := by
  obtain ⟨gs, e, U, us, first, price, _, second, eq, size⟩ := fast_general inv
  obtain ⟨unit, free, len, two⟩ := resources (us.map dual ++ gs.reverse)
  refine ⟨gs, e, U, us, first, price, second, ?_, unit, free, len.trans size, two.trans size⟩
  intro r
  rw [execute, permute, eq]

/-- The asymptotic bound counts the actual compiled two-qubit gates.
For a basis label, applying the displayed free output permutation to
the computed bit vector recovers the requested map. -/
theorem compiled_asymptotic (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ m ≥ N, ∀ M : Matrix (Fin m) (Fin m) (ZMod 2), IsUnit M →
      ∀ score : PivotScore m, ∃ σ τ L U ws, LUTrace score M m σ τ L U ∧
        (∀ r : Reg m, Run 1 (compile ws) (Ket r) =
          Ket (decode (perm (σ.symm.trans τ.symm).symm *ᵥ (M *ᵥ encode r)))) ∧
        IsUnitaryCircuit (compile ws) ∧ QueryCount (compile ws) = 0 ∧
        GateCount (compile ws) = count pair (gates ws) ∧
        (count pair (gates ws) : ℝ) ≤ (1 + ε) * (m : ℝ)^2 / logTwo m := by
  obtain ⟨N, hN, bound⟩ := asymptotic_synthesis ε hε
  refine ⟨N, hN, ?_⟩
  intro m hm M inv score
  obtain ⟨σ, τ, L, U, ws, tr, eq, cost⟩ := bound m hm M inv score
  obtain ⟨unit, free, len, two⟩ := resources ws
  refine ⟨σ, τ, L, U, ws, tr, ?_, unit, free, len.trans two.symm, by rwa [two]⟩
  intro r
  let ρ := σ.symm.trans τ.symm
  have cancel : perm ρ.symm * perm ρ = 1 := perm_cancel ρ.symm
  rw [execute, permute, eq, Matrix.mulVec_mulVec, ← mul_assoc, cancel, one_mul]

end QatlibQuantumCircuits.GreedyCnot22
