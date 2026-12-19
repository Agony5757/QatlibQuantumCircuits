module

public import Mathlib.Data.List.OfFn
public import QatlibQuantumCircuits.Papers.Hopps25.Serial
public import QatlibQuantumCircuits.Papers.Hopps25.Presence

/-!
# Grouping sorted occurrence labels into layers

Levels may have gaps. Empty levels are discarded, and the serial
order of gates is preserved by the grouping.
-/

@[expose] public section

namespace QatlibQuantumCircuits.Hopps25.Level

open BinaryCircuit

abbrev Tag (V : Type*) := ℕ × Cnot V

variable {V : Type*}

def Before (x y : Tag V) : Prop := x.1 ≤ y.1 ∧ (x.1 = y.1 → Apart x.2 y.2)

def Labeled (d : ℕ) (xs : List (Tag V)) : Prop :=
  xs.Pairwise Before ∧ ∀ x ∈ xs, x.1 < d

def Packed (ls : Layers V) : Prop := ∀ gs ∈ ls, gs ≠ [] ∧ Clean gs

theorem unpack_cons {d : ℕ} {x : Tag V} {xs : List (Tag V)} (h : Labeled d (x::xs)) :
    ∃ gs ls, (gs::ls : Layers V).flatten = (x::xs).map Prod.snd ∧
      Packed (gs::ls) ∧ x.1 + (gs::ls).length ≤ d ∧
      ∀ g ∈ gs, (x.1,g) ∈ x::xs := by
  induction xs generalizing x with
  | nil =>
    have hx := h.2 _ List.mem_cons_self
    refine ⟨[x.2],[],rfl,by simp [Packed,Clean],?_,?_⟩
    · simpa using hx
    · simp
  | cons y ys ih =>
    obtain ⟨hb,hp⟩ := List.pairwise_cons.mp h.1
    obtain ⟨gs,ls,hf,hl,hd,hm⟩ := ih (x := y) ⟨hp,fun z hz => h.2 z (List.mem_cons_of_mem _ hz)⟩
    have hxy := (hb y List.mem_cons_self).1
    rcases hxy.eq_or_lt with he|he
    · refine ⟨x.2 :: gs,ls,congrArg (x.2 :: ·) hf,?_,by rw [he]; exact hd,?_⟩
      · intro us hu
        rcases List.mem_cons.mp hu with rfl|hu
        · refine ⟨by simp,List.pairwise_cons.mpr ⟨?_,(hl _ List.mem_cons_self).2⟩⟩
          intro g hg
          exact (hb _ (hm g hg)).2 he
        · exact hl _ (List.mem_cons_of_mem _ hu)
      · intro g hg
        rcases List.mem_cons.mp hg with rfl|hg
        · exact List.mem_cons_self
        · rw [he]
          exact List.mem_cons_of_mem _ (hm g hg)
    · refine ⟨[x.2],gs::ls,congrArg (x.2 :: ·) hf,?_,?_,by simp⟩
      · intro us hu
        rcases List.mem_cons.mp hu with rfl|hu
        · simp [Clean]
        · exact hl _ hu
      · rw [List.length_cons]
        omega

theorem unpack {d : ℕ} {xs : List (Tag V)} (h : Labeled d xs) :
    ∃ ls : Layers V, ls.flatten = xs.map Prod.snd ∧ Packed ls ∧ ls.length ≤ d := by
  cases xs with
  | nil => exact ⟨[],rfl,by simp [Packed],Nat.zero_le _⟩
  | cons x xs =>
    obtain ⟨gs,ls,hf,hl,hd,_⟩ := unpack_cons h
    exact ⟨_,hf,hl,by omega⟩

def stamp : ℕ → Layers V → List (Tag V)
  | _,[] => []
  | k,gs::ls => gs.map (Prod.mk k) ++ stamp (k+1) ls

theorem stamp_range {k : ℕ} {ls : Layers V} {z} (h : z ∈ stamp k ls) :
    k ≤ z.1 ∧ z.1 < k + ls.length := by
  induction ls generalizing k with
  | nil => contradiction
  | cons gs ls ih =>
    rw [stamp,List.mem_append] at h
    rw [List.length_cons]
    rcases h with h|h
    · obtain ⟨g,_,rfl⟩ := List.mem_map.mp h
      simp
    · have := ih h
      omega

theorem stamp_order (ls : Layers V) (hl : Packed ls) (k : ℕ) :
    (stamp k ls).Pairwise Before := by
  induction ls generalizing k with
  | nil => exact .nil
  | cons gs ls ih =>
    rw [stamp,List.pairwise_append,List.pairwise_map]
    refine ⟨List.Pairwise.imp (fun h => ⟨le_rfl,fun _ => h⟩) (hl gs List.mem_cons_self).2,
      ih (fun a ha => hl a (List.mem_cons_of_mem _ ha)) _,?_⟩
    intro x hx y hy
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hx
    have hi := (stamp_range hy).1
    exact ⟨Nat.le_of_succ_le hi,fun h => False.elim ((Nat.ne_of_lt hi) h)⟩

theorem stamp_flat (ls : Layers V) (k : ℕ) : (stamp k ls).map Prod.snd = ls.flatten := by
  induction ls generalizing k with
  | nil => rfl
  | cons gs ls ih => simp [stamp,ih,Function.comp_def]

end QatlibQuantumCircuits.Hopps25.Level
