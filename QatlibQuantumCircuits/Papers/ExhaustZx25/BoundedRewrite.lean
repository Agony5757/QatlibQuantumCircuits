module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Union

/-! # Searching finite rewrite neighborhoods up to a depth bound

Fischbach, Talbot and Bouvry, arXiv:2503.10983v2, §4. Finite
branching allows one to verify the scope of each bounded search.
-/

@[expose] public section

namespace QatlibQuantumCircuits.ExhaustZx25

/-- Candidate diagrams reachable in at most the given number of steps. -/
def candidates {Diagram : Type*} [DecidableEq Diagram] (next : Diagram → Finset Diagram)
    (start : Diagram) : ℕ → Finset Diagram
  | 0 => {start}
  | n + 1 => candidates next start n ∪ (candidates next start n).biUnion next

/-- Increasing the depth bound keeps all previous candidates. -/
theorem candidates_monotone {Diagram : Type*} [DecidableEq Diagram]
    (next : Diagram → Finset Diagram) (start : Diagram) :
    Monotone (candidates next start) := by
  apply monotone_nat_of_le_succ
  intro n
  exact Finset.subset_union_left

/-- Every bounded candidate preserves semantics when each individual
rewrite does. -/
theorem candidates_preserve {Diagram Value : Type*} [DecidableEq Diagram]
    (next : Diagram → Finset Diagram) (semantics : Diagram → Value)
    (sound : ∀ d d', d' ∈ next d → semantics d' = semantics d)
    (start : Diagram) (depth : ℕ) (target : Diagram)
    (member : target ∈ candidates next start depth) : semantics target = semantics start := by
  induction depth generalizing target with
  | zero =>
      simpa [candidates] using congrArg semantics (Finset.mem_singleton.mp member)
  | succ n ih =>
      rcases Finset.mem_union.mp member with old | new
      · exact ih target old
      · obtain ⟨previous, inPrevious, inStep⟩ := Finset.mem_biUnion.mp new
        exact (sound previous target inStep).trans (ih previous inPrevious)

/-- If at least one bounded candidate is extractable, some extractable
candidate attains the best objective value at that depth. -/
theorem exists_best_candidate {Diagram Cost : Type*} [DecidableEq Diagram] [LinearOrder Cost]
    (next : Diagram → Finset Diagram) (extractable : Diagram → Prop) [DecidablePred extractable]
    (objective : Diagram → Cost) (start : Diagram) (depth : ℕ)
    (valid : (Finset.filter extractable (candidates next start depth)).Nonempty) :
    ∃ d ∈ (Finset.filter extractable (candidates next start depth)),
      ∀ other ∈ candidates next start depth, extractable other → objective d ≤ objective other := by
  obtain ⟨d, member, best⟩ := Finset.exists_min_image _ objective valid
  exact ⟨d, member, fun other reach ready => best other (Finset.mem_filter.mpr ⟨reach, ready⟩)⟩

end QatlibQuantumCircuits.ExhaustZx25
