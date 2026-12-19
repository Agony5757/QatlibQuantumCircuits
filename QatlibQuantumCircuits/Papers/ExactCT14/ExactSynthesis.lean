module

public import QatlibQuantumCircuits.Papers.ExactCT14.PairRouting
public import QatlibQuantumCircuits.Papers.ExactCT14.Decomposition

/-!
# Exact Clifford+T synthesis on zero, one or two data qubits

Russell, arXiv:1408.6202v1, §§4.1–4.3. The proof returns a physical alphabet
word compiled to Qatlib's query-free circuit language. The count, unitarity,
action on the data and clean return refer to that single circuit.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ExactCT14

open Qatlib.Foundations.PureStateMath Matrix
open Qatlib.Foundations.QueryWordCore.Circuit
open CT

variable {n k : ℕ} {U : Matrix (Reg n) (Reg n) ℂ}

/-- Linear compilation of an arbitrary elementary product on the indicated data space. -/
theorem compile_product (hn : n ≤ 2) (w : List (Elem (Reg n))) :
    CT.Realizes (ApplyGate (product w)) (65*w.length) := by
  induction w with
  | nil =>
    refine ⟨[],by simp,?_⟩
    intro ψ
    simp [execute,ApplyGate]
  | cons g w ih =>
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm, product_cons]
    apply ((letter_realizes hn g).comp ih).eq
    intro ψ x
    rw [ApplyGate,ApplyGate,← mulVec_mulVec,Elem.mat_vec]

/-- Exact execution, auxiliary-bit return, unitarity and physical cost of one
positive Clifford+T word, all measured in Qatlib. -/
def Implements (U : Matrix (Reg n) (Reg n) ℂ) (bound : ℕ) : Prop :=
  ∃ w : List (Letter n), IsUnitaryCircuit (CT.compile w) ∧
    QueryCount (CT.compile w) = 0 ∧ GateCount (CT.compile w) = w.length ∧
    w.length ≤ bound ∧ ∀ ψ : QState (Reg n),
      Run 1 (CT.compile w) (clean ψ) = clean (ApplyGate U ψ)

theorem Implements.mono {m : ℕ} (h : Implements U k) (le : k ≤ m) : Implements U m := by
  obtain ⟨w,hu,hq,hg,hl,he⟩ := h
  exact ⟨w,hu,hq,hg,hl.trans le,he⟩

/-- The physical gate bound holds for every common exponent, including zero. -/
theorem gate_bound (hn : n ≤ 2) (hu : U ∈ unitaryGroup (Reg n) ℂ) (h : HasExp k U) :
    Implements U (1300*k + 520*2^n) := by
  have hc : Fintype.card (Reg n) = 2^n := by simp [Reg]
  have hd : Fintype.card (Reg n) ≤ 4 := by
    rw [hc]
    rcases show n = 0 ∨ n = 1 ∨ n = 2 by omega with e|e|e <;> rw [e] <;> decide
  obtain ⟨w,hw,he⟩ := elementary_synthesis hd hu h
  have r := compile_product hn w
  rw [he] at r
  rw [hc] at hw
  exact (r.mono (d:=1300*k+520*2^n) (by omega)).program

/-- Main synthesis result, including the existence of the least exponent from
the dyadic entry hypothesis. One clean wire is shared by the entire word. -/
theorem exact_clifford_t (hn : n ≤ 2) (hu : U ∈ unitaryGroup (Reg n) ℂ)
    (hd : ∀ i j, Dyadic (U i j)) :
    ∃ k, LeastExp k U ∧ Implements U (1300*k + 520*2^n) := by
  obtain ⟨k,h⟩ := least_exists hd
  exact ⟨k,h,gate_bound hn hu h.1⟩

/-- The complexity statement of §4.3 with constants and a nonzero threshold. -/
theorem linear_cost (hn : n ≤ 2) (hu : U ∈ unitaryGroup (Reg n) ℂ)
    (h : LeastExp k U) (hk : 1 ≤ k) : Implements U (3380*k) := by
  apply (gate_bound hn hu h.1).mono
  have h2 : 2^n ≤ 4 := by
    rcases show n = 0 ∨ n = 1 ∨ n = 2 by omega with e|e|e <;> rw [e] <;> decide
  omega

/-- In the denominator convention of the abstract the slope is at most doubled. -/
theorem abstract_cost (hn : n ≤ 2) (hu : U ∈ unitaryGroup (Reg n) ℂ) (h : AbstractExp k U) :
    Implements U (2600*k + 520*2^n) := by
  apply (gate_bound hn hu h.bound).mono
  omega

end QatlibQuantumCircuits.ExactCT14
