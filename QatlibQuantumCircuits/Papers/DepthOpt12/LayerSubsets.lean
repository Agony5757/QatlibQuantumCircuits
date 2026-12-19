module

public import QatlibQuantumCircuits.Papers.DepthOpt12.ExactColumns
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-!
# Enumerating each disjoint subset in one fixed order

The empty subset models the all-idle padded step. A pairwise disjoint
word on the physical instruction list has the same matrix as one of the
subsets, whatever the original ordering.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DepthOpt12.Hardware

variable {W : Type*} [DecidableEq W]

def compatible (g h : Instr W) := Disjoint (footprint g) (footprint h)

def accepts (g : Instr W) (l : List (Instr W)) :=
  l.all fun h => decide (Disjoint (footprint g) (footprint h))

theorem accepts_iff (g : Instr W) (l : List (Instr W)) :
    accepts g l ↔ ∀ h ∈ l, compatible g h := by simp [accepts,compatible]

def subsets : List (Instr W) → List (List (Instr W))
  | [] => [[]]
  | g::u =>
    let xs := subsets u
    xs ++ (xs.filter (accepts g)).map (List.cons g)

theorem subsets_legal {v u : List (Instr W)} (h : v ∈ subsets u) : v.Pairwise compatible := by
  induction u generalizing v with
  | nil =>
    have he : v=[] := List.mem_singleton.mp h
    simp [he]
  | cons g u ih =>
    rcases List.mem_append.mp h with hl|hr
    · exact ih hl
    · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hr
      obtain ⟨hm,hg⟩ := List.mem_filter.mp hl
      exact List.pairwise_cons.mpr ⟨(accepts_iff _ _).mp hg,ih hm⟩

theorem subsets_cover (u v : List (Instr W)) (all : ∀ g ∈ v, g ∈ u)
    (h : v.Pairwise compatible) : ∃ w ∈ subsets u, v.Perm w := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact ⟨[],by simp [subsets],.nil⟩
    | cons g v => exact False.elim (List.not_mem_nil (all g List.mem_cons_self))
  | cons g u ih =>
    by_cases hg : g ∈ v
    · have he := List.perm_cons_erase hg
      have hs := he.pairwise h (fun hd => Disjoint.symm hd)
      obtain ⟨ha,hb⟩ := List.pairwise_cons.mp hs
      have hm (b : Instr W) (m : b ∈ v.erase g) : b ∈ u := by
        rcases List.mem_cons.mp (all b (List.mem_of_mem_erase m)) with rfl|p
        · exact False.elim (Finset.disjoint_left.mp (ha _ m) (target_mem _) (target_mem _))
        · exact p
      obtain ⟨w,hw,hp⟩ := ih _ hm hb
      refine ⟨g::w,List.mem_append_right _ (List.mem_map.mpr ⟨w,?_,rfl⟩),
        he.trans (hp.cons g)⟩
      exact List.mem_filter.mpr ⟨hw,(accepts_iff _ _).mpr fun b h' => ha b (hp.mem_iff.mpr h')⟩
    · have hm (b : Instr W) (m : b ∈ v) : b ∈ u := by
        rcases List.mem_cons.mp (all b m) with rfl|p
        · contradiction
        · exact p
      obtain ⟨w,hw,hp⟩ := ih v hm h
      exact ⟨w,List.mem_append_left _ hw,hp⟩

variable [Fintype W]

theorem same_layer {v w : List (Instr W)} (h : v.Pairwise compatible) (hp : v.Perm w) :
    value v = value w :=
  (hp.map gate).prod_eq' (h.map gate disjoint_commute)

open scoped Classical in
/-- Exactly the usual nonempty layer alphabet with identity added for padding. -/
theorem padded_layers (u : List (Instr W)) (h : ∀ g, g ∈ u) :
    ((subsets u).map value).toFinset = insert 1 (device W).catalogue.toFinset := by
  ext M
  simp only [List.mem_toFinset,List.mem_map,Finset.mem_insert,(device W).catalogue_ok M]
  constructor
  · rintro ⟨v,hv,rfl⟩
    by_cases he : v = []
    · left; rw [he,product_nil]
    exact Or.inr ⟨v,⟨he,subsets_legal hv⟩,rfl⟩
  · rintro (rfl|⟨v,hv,rfl⟩)
    · obtain ⟨w,hw,hp⟩ := subsets_cover u [] (by simp) (by simp)
      exact ⟨w,hw,by rw [← same_layer (by simp) hp,product_nil]⟩
    · obtain ⟨w,hw,hp⟩ := subsets_cover u v (fun g _ => h g) hv.2
      exact ⟨w,hw,(same_layer hv.2 hp).symm⟩

end QatlibQuantumCircuits.DepthOpt12.Hardware
