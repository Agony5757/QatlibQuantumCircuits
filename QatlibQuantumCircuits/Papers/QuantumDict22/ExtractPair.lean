module

public import Mathlib.Data.List.Basic

/-! Basis-level extraction of the first matching address–value entry. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

@[expose] public section

namespace QatlibQuantumCircuits.QuantumDict22

/-- Split off the first match and leave the unselected entries in their original order. -/
def extract {A V : Type*} [DecidableEq A] (query : A) :
    List (A × V) → Option (A × V) × List (A × V)
  | [] => (none, [])
  | entry :: rest =>
    if entry.1 = query then (some entry, rest)
    else let (found, kept) := extract query rest
         (found, entry :: kept)

/-- For an arbitrary absent address the abstract extraction has no selected entry and
preserves the entire list. -/
theorem extract_of_missing {A V : Type*} [DecidableEq A] (query : A)
    (entries : List (A × V)) (h : ∀ e ∈ entries, e.1 ≠ query) :
    extract query entries = (none, entries) := by
  induction entries with
  | nil => rfl
  | cons e rest ih =>
    have hhead := h e List.mem_cons_self
    have htail : ∀ e ∈ rest, (e : A × V).1 ≠ query :=
      fun e he => h e (List.mem_cons_of_mem _ he)
    simp [extract, hhead, ih htail]

/-- When the first matching pair follows an arbitrary prefix of nonmatches, the pair is
extracted and remaining entries stay in order. -/
theorem extract_of_match {A V : Type*} [DecidableEq A] (query : A) (value : V)
    (before suffix : List (A × V)) (h : ∀ e ∈ before, e.1 ≠ query) :
    extract query (before ++ (query, value) :: suffix) =
      (some (query, value), before ++ suffix) := by
  induction before with
  | nil => simp [extract]
  | cons e rest ih =>
    have hhead := h e List.mem_cons_self
    have htail : ∀ e ∈ rest, (e : A × V).1 ≠ query :=
      fun e he => h e (List.mem_cons_of_mem _ he)
    simp [extract, hhead, ih htail]

end QatlibQuantumCircuits.QuantumDict22
