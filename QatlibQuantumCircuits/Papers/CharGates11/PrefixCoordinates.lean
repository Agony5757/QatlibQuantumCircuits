module

public import Mathlib.Algebra.Group.Defs

/-! # Prefix coordinates for benchmarking gate sequences

Magesan, Gambetta and Emerson, arXiv:1109.6887v2, Eqs. (3.13)–(3.15).
-/

@[expose] public section

namespace QatlibQuantumCircuits.CharGates11

/-- List of successive prefix products, using the left-composition convention. -/
def prefixes {G : Type*} [Group G] (prior : G) : List G → List G
  | [] => []
  | g :: work => (g * prior) :: prefixes (g * prior) work

/-- Recover each incremental operation from adjacent prefixes. -/
def increments {G : Type*} [Group G] (prior : G) : List G → List G
  | [] => []
  | next :: work => (next * prior⁻¹) :: increments next work

/-- Every finite word is recovered exactly from its prefix labels. -/
theorem increments_prefixes {G : Type*} [Group G] (prior : G) (gates : List G) :
    increments prior (prefixes prior gates) = gates := by
  induction gates generalizing prior with
  | nil => rfl
  | cons g gates ih => simp [prefixes, increments, ih, mul_assoc]

/-- All finite prefix labels are possible, giving the reverse direction
of the reindexing used in the exact finite average. -/
theorem prefixes_increments {G : Type*} [Group G] (prior : G) (labels : List G) :
    prefixes prior (increments prior labels) = labels := by
  induction labels generalizing prior with
  | nil => rfl
  | cons next labels ih => simp [prefixes, increments, ih, mul_assoc]

end QatlibQuantumCircuits.CharGates11
