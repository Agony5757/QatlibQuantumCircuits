module

public import QatlibQuantumCircuits.Papers.CnotHoles23.Slices
public import QatlibQuantumCircuits.Papers.CnotHoles23.Overhead
import Mathlib.Tactic.Ring

/-!
# Comparing bounds with the same physical topology

Independent synthesis of all intervals pays the graph-synthesis bound
for every interval. The comb theorem instead pays for a single pivot at
each hole. These are worst-case caps, not a pointwise comparison of the
two outputs of a particular heuristic.
-/

@[expose] public section

namespace QatlibQuantumCircuits.CnotHoles23.Slices

open BinaryCircuit GraphCnot23 Matrix Benchmark
open Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.CircuitLang.QueryWords

variable {n : ℕ} {G : SimpleGraph (Fin n)} {H : Type*}

def cap (n m : ℕ) := (m+1)*(2*n*(n-1))

theorem separate (hc : G.Preconnected) (s : Parts (Fin n) H) :
    ∃ t : Parts (Fin n) H, List.Forall₂ SameEntry s t ∧
      OnEdges G Finset.univ (cnotList (flatten t)) ∧
      (cnotList (flatten t)).length ≤ number s * (2*n*(n-1)) := by
  induction s with
  | nil => exact ⟨[],.nil,by simp [OnEdges,flatten,cnotList],Nat.zero_le _⟩
  | cons a s ih =>
    obtain ⟨t,ht,he,hb⟩ := ih
    cases a with
    | inr h => exact ⟨.inr h::t,.cons rfl ht,he,hb⟩
    | inl gs =>
      obtain ⟨u,hu,hg,_,_,_,_,_,_,hl⟩ := execute_synthesis hc _ (word_unit gs)
      refine ⟨.inl u::t,.cons hg.symm ht,?_,?_⟩
      · rw [flatten,cnotList_append,cnotList_block];exact hu.append he
      · rw [flatten,cnotList_append,cnotList_block,List.length_append,number,
          Nat.succ_mul,Nat.add_comm u.length]
        exact Nat.add_le_add hb hl

theorem slice_route (hc : G.Preconnected) (w : Word (Fin n) H) :
    ∃ v : Word (Fin n) H, cuts v = cuts w ∧ OnEdges G Finset.univ (cnotList v) ∧
      (cnotList v).length ≤ cap n (cuts w).length ∧
      ∀ p : H → Local, ∀ ψ, Run 1 (physical p v) ψ = Run 1 (physical p w) ψ := by
  obtain ⟨t,ht,he,hb⟩ := separate hc (split [] w)
  have hw : flatten (split [] w) = w := recover _ _
  rw [number_split] at hb
  refine ⟨flatten t,(unchanged ht).symm.trans (congrArg cuts hw),he,hb,?_⟩
  intro p ψ
  have eq := equivalent ht p
  rw [hw] at eq
  rw [run_denote,run_denote,physical_eq p eq.symm]

/-- The explicit saving between the two certified budgets. -/
theorem cap_difference (n m : ℕ) :
    cap n m = budget n m + m*(2*(n-2)*(n-1)) := by
  cases n with
  | zero => simp [cap,budget]
  | succ n =>
    cases n with
    | zero => simp [cap,budget]
    | succ n =>
      simp only [cap,budget,Nat.succ_sub_one,show n+1+1-2=n by omega]
      ring

theorem compare_caps {k : ℕ} (hk : 0 < k) (n m : ℕ) :
    overhead k (budget n m) ≤ overhead k (cap n m) := by
  by_contra! h
  have hb := (overhead_lt hk).mp h
  rw [cap_difference] at hb
  omega

/-- Both programs are chosen uniformly over later black-box operations. -/
theorem both_routes (hc : G.Preconnected) (w : Word (Fin n) H) :
    ∃ u v : Word (Fin n) H, cuts u = cuts w ∧ cuts v = cuts w ∧
      OnEdges G Finset.univ (cnotList u) ∧ OnEdges G Finset.univ (cnotList v) ∧
      (cnotList u).length ≤ budget n (cuts w).length ∧
      (cnotList v).length ≤ cap n (cuts w).length ∧
      ∀ p : H → Local, ∀ ψ, Run 1 (physical p u) ψ = Run 1 (physical p w) ψ ∧
        Run 1 (physical p v) ψ = Run 1 (physical p w) ψ := by
  obtain ⟨u,h₁,e₁,l₁,a₁,_⟩ := route hc w
  obtain ⟨v,h₂,e₂,l₂,a₂⟩ := slice_route hc w
  exact ⟨u,v,h₁,h₂,e₁,e₂,l₁,l₂,fun p ψ => ⟨a₁ p ψ,a₂ p ψ⟩⟩

end QatlibQuantumCircuits.CnotHoles23.Slices
