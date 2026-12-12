module

public import Mathlib.Basic.ExistsUnique
public import Mathlib.Logic.Relation

/-! # Terminal forms of a confluent rewrite system

Biamonte and Nasrallah, arXiv:2301.05717v1, Definitions 6, 8 and 9.
-/

@[expose] public section

namespace QatlibQuantumCircuits.HeisenbergZx23

open Relation

/-- All finite rewrite descendants of a terminal term are equal to it. -/
def Terminal {Term : Type*} (step : Term → Term → Prop) (x : Term) : Prop :=
  ∀ y, ReflTransGen step x y → x = y

/-- Terminal forms reachable from a common term coincide under confluence. -/
theorem terminal_descendants_eq {Term : Type*} {step : Term → Term → Prop}
    (confluent : ∀ a b c, ReflTransGen step a b → ReflTransGen step a c →
      Join (ReflTransGen step) b c)
    {a b c : Term} (ab : ReflTransGen step a b) (ac : ReflTransGen step a c)
    (hb : Terminal step b) (hc : Terminal step c) : b = c := by
  obtain ⟨d, bd, cd⟩ := confluent a b c ab ac
  exact (hb d bd).trans (hc d cd).symm

/-- When all terms admit a terminal descendant, confluence identifies a unique one. -/
theorem existsUnique_terminal_descendant {Term : Type*} {step : Term → Term → Prop}
    (normalizing : ∀ a, ∃ b, ReflTransGen step a b ∧ Terminal step b)
    (confluent : ∀ a b c, ReflTransGen step a b → ReflTransGen step a c →
      Join (ReflTransGen step) b c) (a : Term) :
    ∃! b, ReflTransGen step a b ∧ Terminal step b := by
  obtain ⟨b, ab, hb⟩ := normalizing a
  exact ⟨b, ⟨ab, hb⟩, fun _ hc => terminal_descendants_eq confluent hc.1 ab hc.2 hb⟩

end QatlibQuantumCircuits.HeisenbergZx23
