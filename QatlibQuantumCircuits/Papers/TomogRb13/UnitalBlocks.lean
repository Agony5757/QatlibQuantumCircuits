module

public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.Module.Equiv.Basic

/-! # Reconstructing the unital block of a trace-preserving composition

Kimmel and collaborators, arXiv:1306.2348v2, Eq. (IV.3), Lemma IV.2 and Appendix B.
-/

@[expose] public section

namespace QatlibQuantumCircuits.TomogRb13

/-- In the trace-preserving block form the trace coordinate is constant, and
the traceless coordinate receives a trace-dependent shift. -/
def tracePreservingBlock {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    (core : V →ₗ[R] V) (shift : V) (state : R × V) : R × V :=
  (state.1, core state.2 + state.1 • shift)

/-- On any traceless input, the traceless block of a composition is the
composition of its two traceless blocks. -/
theorem traceless_composition {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    (after before : V →ₗ[R] V) (afterShift beforeShift v : V) :
    tracePreservingBlock after afterShift (tracePreservingBlock before beforeShift (0, v)) =
      (0, after (before v)) := by
  simp [tracePreservingBlock]

/-- Applying an inverse of the prior traceless block recovers the later core. -/
theorem reconstruct_traceless_block {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    (after : V →ₗ[R] V) (before : V ≃ₗ[R] V) (afterShift beforeShift v : V) :
    (tracePreservingBlock after afterShift
      (tracePreservingBlock before.toLinearMap beforeShift (0, before.symm v))).2 = after v := by
  rw [traceless_composition]
  simp

end QatlibQuantumCircuits.TomogRb13
