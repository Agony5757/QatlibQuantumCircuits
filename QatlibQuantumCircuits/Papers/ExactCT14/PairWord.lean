module

public import QatlibQuantumCircuits.Papers.ExactCT14.Clean
import Mathlib.Tactic.FinCases

/-!
# Selecting one basis label or a pair of labels

At most two bit tests identify a basis label. Once a target is selected, at most
one other bit is present. The orientation of the two chosen labels matters for
the minus sign of the Hadamard.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ExactCT14.CT

open Qatlib.Foundations.PureStateMath

variable {n : ℕ}

/-- All data labels in dimension 1, 2 or 4 can be marked by two bit tests. -/
theorem mark_label (hn : n ≤ 2) (i : Reg n) :
    ∃ s t : Test (Fin n), ∀ x : Reg n, (s.on x && t.on x) = true ↔ x=i := by
  rcases show n = 0 ∨ n = 1 ∨ n = 2 by omega with rfl|rfl|rfl
  · refine ⟨.always,.always,fun x => ?_⟩
    exact ⟨fun _ => funext fun j => Fin.elim0 j,fun _ => rfl⟩
  · refine ⟨.bit 0 (i 0),.always,fun x => ?_⟩
    simp only [Test.on,Bool.and_true,beq_iff_eq]
    exact ⟨fun h => funext (fun j => by fin_cases j; exact h), fun h => by rw [h]⟩
  · refine ⟨.bit 0 (i 0),.bit 1 (i 1),fun x => ?_⟩
    simp only [Test.on,Bool.and_eq_true,beq_iff_eq]
    constructor
    · rintro ⟨a,b⟩
      funext j
      fin_cases j
      · exact a
      · exact b
    · rintro rfl; simp

/-- One-level phase at any basis label, including the zero-qubit scalar. -/
theorem phase_realizes (hn : n ≤ 2) (i : Reg n) :
    Realizes (Elem.phase i).act 65 := by
  obtain ⟨s,t,h⟩ := mark_label hn i
  apply (mark_realizes s t).eq
  intro ψ x
  simp only [phaseIf,Elem.act,h]
  split
  next e => rw [e]
  next => rfl

/-- For two or fewer data wires, there is at most one possible control. -/
theorem other_unique (hn : n ≤ 2) (t : Fin n) (a b : Other t) : a=b := by
  have ha := a.property
  have hb := b.property
  apply Subtype.ext
  omega

/-- One equality test suffices away from a specified target. -/
theorem other_test (hn : n ≤ 2) (t : Fin n) (i : Reg n) :
    ∃ s : Test (Other t), ∀ x : Reg n, s.on (controls t x) = true ↔
      ∀ j, j ≠ t → x j = i j := by
  by_cases ex : ∃ j : Fin n, j ≠ t
  · obtain ⟨j,hj⟩ := ex
    refine ⟨.bit ⟨j,hj⟩ (i j),fun x => ?_⟩
    simp only [Test.on,controls,beq_iff_eq]
    constructor
    · intro he l hl
      have h : l = j := congrArg Subtype.val (other_unique hn t ⟨l,hl⟩ ⟨j,hj⟩)
      rwa [h]
    · exact fun h => h _ hj
  · exact ⟨.always,fun _ => ⟨fun _ j hj => (ex ⟨j,hj⟩).elim,fun _ => rfl⟩⟩

/-- Two supported operations on a pair of basis levels. -/
inductive Kind where
  | exchange | hadamard

namespace Kind

def first : Kind → ℂ → ℂ → ℂ
  | .exchange => fun _ y => y
  | .hadamard => fun x y => (x+y)/rTwo

def second : Kind → ℂ → ℂ → ℂ
  | .exchange => fun x _ => x
  | .hadamard => fun x y => (x-y)/rTwo

/-- The ordered pair action at the data level. -/
def pair (k : Kind) (i j : Reg n) (ψ : QState (Reg n)) (x : Reg n) :=
  if x=i then k.first (ψ i) (ψ j) else if x=j then k.second (ψ i) (ψ j) else ψ x

/-- The corresponding action within a single target bit, with orientation p. -/
def localPair (k : Kind) (p : Bool) (v : Vec) (b : Bool) :=
  if b=p then k.first (v p) (v (!p)) else k.second (v p) (v (!p))

variable {α : Type*}

/-- Choose the local circuit including the ordering of the two labels. -/
def word (k : Kind) (p : Bool) (s : Test α) : List (Prim α) :=
  match k with
  | .exchange => Prim.controlled s
  | .hadamard => if p then Prim.flipWord ++ Prim.controlledH s ++ Prim.flipWord
    else Prim.controlledH s

theorem word_length (k : Kind) (p : Bool) (s : Test α) : (word k p s).length ≤ 26 := by
  have := Prim.controlledH_length s
  have := Prim.controlled_length s
  cases k <;> cases p <;> simp [word,Prim.flipWord] <;> omega

/-- The action of either ordering, conditional on the other bit test. -/
theorem word_correct (k : Kind) (p : Bool) (s : Test α) (x : α → Bool) (v : Vec) :
    Prim.run x (word k p s) v = if s.on x then k.localPair p v else v := by
  cases k <;> cases p <;> simp only [word,ite_true,Bool.false_eq_true,ite_false,Prim.run_append,
    Prim.run_flip,Prim.run_controlled,Prim.run_controlledH]
  all_goals
    funext b
    cases e : s.on x <;> cases b <;> simp [toggle,localPair,first,second,mix]

end Kind

end QatlibQuantumCircuits.ExactCT14.CT
