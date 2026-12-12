module

public import Mathlib.Algebra.Order.Group.Nat

/-! # Fault boundedness and equivalence

Rüsch, Kissinger and Rodatz, arXiv:2510.08477v4, Definitions 2.6
and 2.10–2.11. A fault is detectable when its induced map is zero.
-/

@[expose] public section

namespace QatlibQuantumCircuits.FaultZx26

/-- A weighted family of induced maps indexed by its possible faults. -/
structure FaultModel (Effect : Type*) where
  Fault : Type*
  weight : Fault → ℕ
  effect : Fault → Effect

/-- Below the threshold, every undetectable fault has a match in the
second model with the same effect at no greater weight. -/
def BoundedBy {Effect : Type*} [Zero Effect] (threshold : ℕ)
    (first second : FaultModel Effect) : Prop :=
  ∀ fault : first.Fault, first.weight fault < threshold →
    first.effect fault = 0 ∨ ∃ matchFault : second.Fault,
      second.weight matchFault ≤ first.weight fault ∧
      first.effect fault = second.effect matchFault

/-- A match followed by a second match gives a direct match.
Detectability of either intermediate effect gives zero. -/
theorem boundedBy_trans {Effect : Type*} [Zero Effect] {threshold : ℕ}
    {first second third : FaultModel Effect}
    (h₁ : BoundedBy threshold first second) (h₂ : BoundedBy threshold second third) :
    BoundedBy threshold first third := by
  intro fault small
  rcases h₁ fault small with detected | ⟨matchFault, weight, same⟩
  · exact Or.inl detected
  rcases h₂ matchFault (lt_of_le_of_lt weight small) with detected | ⟨lastFault, lastWeight, lastSame⟩
  · exact Or.inl (same.trans detected)
  · exact Or.inr ⟨lastFault, lastWeight.trans weight, same.trans lastSame⟩

/-- Mutual fault boundedness at any fixed cutoff is an equivalence relation. -/
theorem equivalent_at {Effect : Type*} [Zero Effect] (threshold : ℕ) :
    Equivalence (fun first second : FaultModel Effect =>
      BoundedBy threshold first second ∧ BoundedBy threshold second first) := by
  constructor
  · intro model
    have self : BoundedBy threshold model model := fun fault _ => Or.inr ⟨fault, le_rfl, rfl⟩
    exact ⟨self, self⟩
  · intro _ _ h
    exact ⟨h.2, h.1⟩
  · intro _ _ _ h₁ h₂
    exact ⟨boundedBy_trans h₁.1 h₂.1, boundedBy_trans h₂.2 h₁.2⟩

end QatlibQuantumCircuits.FaultZx26
