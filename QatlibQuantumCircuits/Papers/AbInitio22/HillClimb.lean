module

public import Mathlib.Data.Finset.Max

/-! # Monotone selection in the finite hill-climbing neighborhood

The ab initio circuit synthesis study arXiv:2206.11245v1, §III.F.1,
compares the objective values of the circuits in a finite neighborhood.
-/

@[expose] public section

namespace QatlibQuantumCircuits.AbInitio22

/-- Among finitely many trials and the incumbent, there is an objective
minimizer whose value is no larger than that of the incumbent. -/
theorem exists_nonincreasing_choice {State Cost : Type*} [DecidableEq State] [LinearOrder Cost]
    (trials : Finset State) (incumbent : State) (objective : State → Cost) :
    ∃ selected ∈ insert incumbent trials, objective selected ≤ objective incumbent ∧
      ∀ trial ∈ trials, objective selected ≤ objective trial := by
  obtain ⟨selected, membership, least⟩ :=
    Finset.exists_min_image (insert incumbent trials) objective ⟨incumbent, Finset.mem_insert_self _ _⟩
  refine ⟨selected, membership, least incumbent (Finset.mem_insert_self _ _), ?_⟩
  intro trial inTrials
  exact least trial (Finset.mem_insert_of_mem inTrials)

end QatlibQuantumCircuits.AbInitio22
