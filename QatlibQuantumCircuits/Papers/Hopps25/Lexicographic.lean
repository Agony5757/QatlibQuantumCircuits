module

public import QatlibQuantumCircuits.Papers.Hopps25.Incremental

/-!
# Exact lexicographic optimization in either order

Optimality is for the prescribed parity-table realization problem. It
does not presume that the table is unique for a unitary at fixed angles.
-/

@[expose] public section

namespace QatlibQuantumCircuits.Hopps25

open BinaryCircuit Search

variable {V H : Type*} [Fintype V] [DecidableEq V]

def Best (J : Job V H) (s : Bool) (ls : Layers V) :=
  Solution J false ls ∧ ∀ ms, Solution J false ms →
    primary s ls ≤ primary s ms ∧
      (primary s ls = primary s ms → secondary s ls ≤ secondary s ms)

variable (J : Job V H) [DecidableRel J.graph.Adj] (s : Bool)

def solve (n : ℕ) : Option (ℕ × ℕ) :=
  (rise (firstTest J s) n).map fun k =>
    (k,descend (secondTest J s k) (limit s (Fintype.card V) k))

theorem raise_bound (k i j : ℕ) (h : i ≤ j) (hi : secondTest J s k i = true) :
    secondTest J s k j = true := by
  obtain ⟨ls,hl,he,hb⟩ := (secondTest_iff ..).mp hi
  exact (secondTest_iff ..).mpr ⟨ls,hl,he,hb.trans h⟩

theorem seed {k : ℕ} (hk : firstTest J s k = true) :
    secondTest J s k (limit s (Fintype.card V) k) = true := by
  obtain ⟨ls,h,rfl⟩ := (firstTest_iff ..).mp hk
  exact (secondTest_iff ..).mpr ⟨ls,h,rfl,bounded h s⟩

theorem impossible (n : ℕ) :
    solve J s n = none ↔ ∀ ls, Solution J false ls → n < primary s ls := by
  rw [solve,Option.map_eq_none_iff,rise_none]
  constructor
  · intro h ls hl
    exact Nat.lt_of_not_ge (fun he => h _ he ((firstTest_iff ..).mpr ⟨ls,hl,rfl⟩))
  · intro h i hi hp
    obtain ⟨ls,hl,rfl⟩ := (firstTest_iff ..).mp hp
    exact (h ls hl).not_ge hi

theorem optimal {n a b : ℕ} (he : solve J s n = some (a,b)) :
    a ≤ n ∧ ∃ ls, Best J s ls ∧ primary s ls = a ∧ secondary s ls = b := by
  obtain ⟨k,hk,h⟩ := Option.map_eq_some_iff.mp he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  obtain ⟨hn,hf⟩ := rise_some hk
  have hs := descend_least (raise_bound J s k) (seed J s hf.1)
  obtain ⟨ls,hl,ha,hb⟩ := (secondTest_iff ..).mp hs.1
  have hm : ∀ ms, Solution J false ms → primary s ms = k →
      descend (secondTest J s k) (limit s (Fintype.card V) k) ≤ secondary s ms :=
    fun ms h e => hs.2 _ ((secondTest_iff ..).mpr ⟨ms,h,e,le_rfl⟩)
  refine ⟨hn,ls,⟨hl,?_⟩,ha,le_antisymm hb (hm ls hl ha)⟩
  intro ms hms
  rw [ha]
  exact ⟨hf.2 _ ((firstTest_iff ..).mpr ⟨ms,hms,rfl⟩),fun h' => hb.trans (hm ms hms h'.symm)⟩

theorem solves {n : ℕ} {ls : Layers V} (h : Solution J false ls) (hn : primary s ls ≤ n) :
    ∃ ms, Best J s ms ∧ solve J s n = some (primary s ms,secondary s ms) := by
  cases he : solve J s n with
  | none => exact False.elim (((impossible ..).mp he ls h).not_ge hn)
  | some v =>
    obtain ⟨a,b⟩ := v
    obtain ⟨_,ms,hm,rfl,rfl⟩ := optimal J s he
    exact ⟨ms,hm,rfl⟩

end QatlibQuantumCircuits.Hopps25
