module

public import QatlibQuantumCircuits.Papers.Hopps25.Lexicographic
public import QatlibQuantumCircuits.Papers.Hopps25.FiniteBound
public import QatlibQuantumCircuits.Papers.Hopps25.Uniform

/-!
# End-to-end synthesis for prescribed rows on a coupling graph

The finite exhaustive bounds establish completeness, without any claim
of practical efficiency for enumeration. A shorter incumbent suffices.
-/

@[expose] public section

namespace QatlibQuantumCircuits.Hopps25

open BinaryCircuit CnotHoles23 Matrix
open Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CircuitLang.QueryWords

variable {V H : Type*} [Fintype V] [DecidableEq V] (J : Job V H)

def horizon := (2 * J.terms.length + 1) * matrixCap (Fintype.card V)

variable [DecidableRel J.graph.Adj] (s : Bool)

/-- Any incumbent, including a serial circuit, provides a sound upper bound. -/
theorem from_word {gs : List (Cnot V)} (hg : J.Accepts gs) {k : ℕ} (hk : gs.length ≤ k) :
    ∃ ls, Best J s ls ∧ solve J s k = some (primary s ls,secondary s ls) :=
  solves J s (hg.serialize false) (by cases s <;> simpa [primary] using hk)

theorem total_search : solve J s (horizon J) ≠ none ↔ ∃ w, J.Realizes w := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,he⟩ := Option.ne_none_iff_exists'.mp h
    obtain ⟨_,ls,hb,_,_⟩ := optimal J s he
    obtain ⟨w,_,hw⟩ := (accepts_iff ..).mp hb.1.2
    exact ⟨w,hw⟩
  · rintro ⟨w,hw⟩
    obtain ⟨gs,hg,hk⟩ := finite_bound ((accepts_iff J _).mpr ⟨w,rfl,hw⟩)
    obtain ⟨ls,_,he⟩ := from_word J s hg hk
    unfold horizon
    rw [he]
    simp

theorem connected_search (h : J.graph.Preconnected) (hi : J.start = 1)
    (hu : IsUnit J.goal) (hn : ∀ p ∈ J.terms, p.2 ≠ 0) :
    ∃ ls, Best J s ls ∧ solve J s ((2 * J.terms.length + 1) * rowCap (Fintype.card V)) =
      some (primary s ls,secondary s ls) := by
  obtain ⟨gs,hg,hk⟩ := routed_bound h hu J.terms hn
  exact from_word J s (gs := gs) (by simpa only [← hi] using hg) hk

variable {n : ℕ}

/-- Reads the optimum into an actual chronological circuit, including all
rotations and the original query-free resource counts. -/
theorem synthesize {P : Job (Fin n) H} [DecidableRel P.graph.Adj] {k a b : ℕ}
    (hi : P.start = 1) (h : solve P s k = some (a,b)) :
    ∃ ls w, Best P s ls ∧ primary s ls = a ∧ secondary s ls = b ∧
      cnotList w = ls.flatten ∧ P.Realizes w ∧
      ∀ δ θ : H → ℝ, IsUnitaryCircuit (program w δ θ) ∧ QueryCount (program w δ θ) = 0 ∧
        GateCount (program w δ θ) = ls.flatten.length + P.terms.length ∧
        ∀ ψ x, Run 1 (program w δ θ) ψ (decode (P.goal *ᵥ x)) =
          cis (phaseSum δ θ P.terms x) * ψ (decode x) := by
  obtain ⟨_,ls,hb,ha,hc⟩ := optimal P s h
  obtain ⟨w,he,hw,hr⟩ := uniform_implementation hb.1.2 hi
  exact ⟨ls,w,hb,ha,hc,he,hw,hr⟩

end QatlibQuantumCircuits.Hopps25
