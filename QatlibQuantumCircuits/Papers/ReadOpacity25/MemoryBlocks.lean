module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Dephasing and the partial trace in a finite memory-block model. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

@[expose] public section

open scoped BigOperators
namespace QatlibQuantumCircuits.ReadOpacity25

variable {M V R : Type*} [Semiring R] [AddCommMonoid V] [Module R V]

/-- Dephase the memory coordinates of a block matrix. -/
def dephase [DecidableEq M] (ρ : M → M → V) : M → M → V :=
  fun a b => if a = b then ρ a b else 0

/-- Apply linear maps that act on each ordered pair of memory labels separately. -/
def evolve (maps : List (M → M → V →ₗ[R] V)) (ρ : M → M → V) : M → M → V :=
  maps.foldl (fun state next a b => next a b (state a b)) ρ

/-- The accessible operator after tracing over the memory indices. -/
def traceMemory (memory : Finset M) (ρ : M → M → V) : V :=
  ∑ a ∈ memory, ρ a a

/-- Any finite composition of linear operations acting separately on ordered pairs of memory
labels commutes with deletion of off-diagonal blocks. -/
theorem dephase_commutes [DecidableEq M] (maps : List (M → M → V →ₗ[R] V))
    (ρ : M → M → V) : dephase (evolve maps ρ) = evolve maps (dephase ρ) := by
  induction maps generalizing ρ with
  | nil => rfl
  | cons next rest ih =>
    simp only [evolve, List.foldl_cons] at ih ⊢
    have h : dephase (fun a b => next a b (ρ a b)) =
        fun a b => next a b (dephase ρ a b) := by
      funext a b
      by_cases hab : a = b <;> simp [dephase, hab]
    rw [← h, ih]

/-- Summing diagonal memory blocks after such a composition gives the same accessible operator
for the original or dephased input. -/
theorem accessible_dephasing [DecidableEq M] (memory : Finset M)
    (maps : List (M → M → V →ₗ[R] V)) (ρ : M → M → V) :
    traceMemory memory (evolve maps ρ) = traceMemory memory (evolve maps (dephase ρ)) := by
  rw [← dephase_commutes]
  simp [traceMemory, dephase]

end QatlibQuantumCircuits.ReadOpacity25
