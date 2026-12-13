module

public import Mathlib.Data.Bool.Basic
public import Mathlib.Data.List.Basic

/-! # Indexed branch loading in a hybrid QRAM

arXiv:2303.05207v2, Eqs. (2)–(3) and Fig. 5.
-/

@[expose] public section

namespace QatlibQuantumCircuits.HybridQram23

/-- Each schedule entry loads one high-address branch and leaves the
other branches' data buses alone. -/
def runStages {H L : Type*} [DecidableEq H] (memory : H → L → Bool)
    (selected : H) (i : L) : List H → Bool → Bool
  | [], bus => bus
  | stage :: rest, bus =>
    runStages memory selected i rest
      (if stage = selected then Bool.xor bus (memory selected i) else bus)

/-- With no scheduled occurrence of the selected branch, the data bus
is preserved. -/
theorem absent_branch {H L : Type*} [DecidableEq H] (memory : H → L → Bool)
    (selected : H) (i : L) (stages : List H) (bus : Bool) (h : selected ∉ stages) :
    runStages memory selected i stages bus = bus := by
  induction stages generalizing bus with
  | nil => rfl
  | cons stage rest ih =>
    have hHead : stage ≠ selected := fun he => h (List.mem_cons.mpr (Or.inl he.symm))
    have hTail : selected ∉ rest := fun hm => h (List.mem_cons_of_mem _ hm)
    simp [runStages, hHead, ih _ hTail]

/-- A schedule with no repeat loads each present high-address branch
exactly once, recovering the full lookup on covered branches. -/
theorem present_branch_once {H L : Type*} [DecidableEq H] (memory : H → L → Bool)
    (selected : H) (i : L) (stages : List H) (bus : Bool)
    (unique : stages.Nodup) (h : selected ∈ stages) :
    runStages memory selected i stages bus = Bool.xor bus (memory selected i) := by
  induction stages generalizing bus with
  | nil => simp at h
  | cons stage rest ih =>
    have hUnique := List.nodup_cons.mp unique
    by_cases hHead : stage = selected
    · subst stage
      rw [runStages, ite_eq_left rfl, absent_branch memory selected i rest _ hUnique.1]
    · have hTail : selected ∈ rest := (List.mem_cons.mp h).resolve_left (Ne.symm hHead)
      rw [runStages, ite_eq_right hHead, ih bus hUnique.2 hTail]

end QatlibQuantumCircuits.HybridQram23
