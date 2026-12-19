module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.GreedyPath

/-!
# Guarded selection, path extension and fallback

The admissibility predicate may test a cost that includes the final
return. A successful pivot belongs to the candidate it selected.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ApproxDiag24.Path

variable {α : Type*}

abbrev Proposal (α : Type*) := List α → α → List α → Prop

def Append (R : α → α → Prop) : Proposal α :=
  fun p x q => x ∉ p ∧ Adjacent R p x ∧ q = p ++ [x]

def Rotate (R : α → α → Prop) : Proposal α :=
  fun p x q => x ∉ p ∧ ∃ l a b r z,
    p = l ++ [a] ++ b::r ∧ (b::r).getLast? = some z ∧
      R a z ∧ R b x ∧ q = l ++ [a] ++ (b::r).reverse ++ [x]

def Legal (R : α → α → Prop) (P : Proposal α) :=
  ∀ p x q, Valid R p → P p x q → Valid R q ∧ Grows p q x

theorem append_legal (R : α → α → Prop) : Legal R (Append R) := by
  rintro p x q h ⟨hx,⟨z,hz,he⟩,rfl⟩
  exact snoc h hz he hx

theorem rotation_legal {R : α → α → Prop} (hr : ∀ {a b}, R a b → R b a) : Legal R (Rotate R) := by
  rintro p x q h ⟨hx,l,a,b,r,z,rfl,hz,ha,hb,rfl⟩
  exact rotate hr h hz ha hb hx

def candidates (P : Proposal α) (ok : List α → Prop) (active : α → Prop) (p : List α) (x : α) :=
  active x ∧ ∃ q, P p x q ∧ ok q

variable [Fintype α]

open scoped Classical in
def choose (P : Proposal α) (ok : List α → Prop) (active : α → Prop) (score : List α → α → ℝ)
    (p : List α) : Option (List α) :=
  if h : ∃ x, candidates P ok active p x then
    some ((best_exists (score p) _ h).choose_spec.1.2.choose)
  else none

variable {P : Proposal α} {ok : List α → Prop} {active : α → Prop}
  {score : List α → α → ℝ} {p q : List α}

theorem choose_best (he : choose P ok active score p = some q) :
    ∃ x, Best (score p) (candidates P ok active p) x ∧ P p x q ∧ ok q := by
  unfold choose at he
  split at he
  · rename_i h
    obtain rfl := Option.some.inj he
    have hb := (best_exists (score p) _ h).choose_spec
    exact ⟨_,hb,hb.1.2.choose_spec⟩
  · contradiction

theorem choose_none :
    choose P ok active score p = none ↔ ¬∃ x, candidates P ok active p x := by simp [choose]

theorem choose_progress {R : α → α → Prop} (h : Legal R P) :
    Progress R ok (choose P ok active score) := by
  intro l u hl _ he
  obtain ⟨x,_,hx,ho⟩ := choose_best he
  have hv := h l x u hl hx
  exact ⟨hv.1,ho,x,hv.2⟩

end QatlibQuantumCircuits.ApproxDiag24.Path
