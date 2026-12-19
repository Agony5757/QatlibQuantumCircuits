module

public import QatlibQuantumCircuits.Papers.DepthOpt12.Layering
public import QatlibQuantumCircuits.Papers.DepthOpt12.TableCardinality
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn

/-!
# Recovering actual gates from a layer search

The finite catalogue enumerates all nonempty disjoint layers. Equality and
enumeration here are mathematical specifications. The ordered search cost is
treated separately. Both completeness and minimality refer to dependency paths
of primitive gates and not to the primitive word length.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DepthOpt12.Device

variable {A W G : Type*} [Group G] (D : Device A W G)

/-- A concatenation of legal layers bounds the critical path of all gates. -/
theorem flatten_depth (ls : List (List A)) (h : ∀ l ∈ ls, D.Layer l) :
    D.Depth ls.flatten ls.length := by
  induction ls with
  | nil => exact D.depth_nil
  | cons l ls ih =>
    rw [List.flatten_cons,List.length_cons,Nat.add_comm]
    exact D.depth_append (D.layer_depth (h l List.mem_cons_self).2)
      (ih (fun u hu => h u (List.mem_cons_of_mem _ hu)))

theorem flatten_value (ls : List (List A)) :
    D.value ls.flatten = (ls.map D.value).prod := by
  induction ls with
  | nil => rfl
  | cons l ls ih => rw [List.flatten_cons,value_append,ih,List.map_cons,List.prod_cons]

/-- Completeness and soundness of a layer table. -/
def Library (L : List G) : Prop := ∀ g, g ∈ L ↔ ∃ l, D.Layer l ∧ D.value l = g

/-- Expand a word of catalogue values into disjoint layers with linked witnesses. -/
theorem expand {L : List G} (good : D.Library L) {w : List G} (hw : ∀ g ∈ w, g ∈ L) :
    ∃ ls : List (List A), (∀ u ∈ ls, D.Layer u) ∧ ls.map D.value = w := by
  induction w with
  | nil => exact ⟨[],by simp⟩
  | cons a w ih =>
    obtain ⟨u,hu,he⟩ := (good a).mp (hw a List.mem_cons_self)
    obtain ⟨ls,hl,hg⟩ := ih (fun b hb => hw b (List.mem_cons_of_mem _ hb))
    exact ⟨u::ls,by simp [hu,he,hg]; exact hl⟩

/-- Critical-path budget and product membership up to that budget are equivalent. -/
theorem feasible_iff {L : List G} (good : D.Library L) (U : G) (cap : ℕ) :
    (∃ w : List A, D.Depth w cap ∧ D.value w = U) ↔
      ∃ d ≤ cap, U ∈ depthSet (allowed L) d := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨ls,hl,hg,_,he⟩ := D.schedule hw
    refine ⟨_,hl,ls.map D.value,List.length_map _,?_,?_⟩
    · intro g h
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      exact (good _).mpr ⟨u,hg _ hu,rfl⟩
    · rw [← D.flatten_value,← he]
  · rintro ⟨d,hd,w,hw,hm,rfl⟩
    obtain ⟨ls,hg,rfl⟩ := D.expand good hm
    rw [List.length_map] at hw
    exact ⟨ls.flatten,fun p hp hc => (D.flatten_depth ls hg p hp hc).trans (hw.le.trans hd),
      D.flatten_value _⟩

/-- Lift any optimum of layer products to an optimum among all primitive circuits. -/
theorem realize_optimum {L : List G} (good : D.Library L) {U : G} {cap : ℕ} {w : List G}
    (h : optimal L U cap w) :
    ∃ ls : List (List A), ls.map D.value = w ∧ (∀ u ∈ ls, D.Layer u) ∧
      D.value ls.flatten = U ∧ D.Depth ls.flatten w.length ∧ w.length ≤ cap ∧
      ∀ (v : List A) (d : ℕ), D.Depth v d → D.value v = U → w.length ≤ d := by
  obtain ⟨hl,hm,hg,hmin⟩ := h
  obtain ⟨ls,hls,rfl⟩ := D.expand good hm
  refine ⟨ls,rfl,hls,(D.flatten_value ls).trans hg,?_,hl,?_⟩
  · rw [List.length_map]; exact D.flatten_depth ls hls
  · intro v d hv he
    obtain ⟨k,hk,hf⟩ := (D.feasible_iff good U d).mp ⟨v,hv,he⟩
    exact le_trans (le_of_not_gt fun hlt => hmin k hlt hf) hk

variable [Fintype A]

/-- No gate can occur twice in the same disjoint layer. -/
theorem length_bound {u : List A} (hu : D.Layer u) : u.length ≤ Fintype.card A := by
  have h : u.Nodup := hu.2.imp (by
    intro a b he hab
    subst b
    obtain ⟨w,hw⟩ := D.active a
    exact Finset.disjoint_left.mp he hw hw)
  exact h.length_le_card

open scoped Classical

/-- A finite catalogue deduplicated by actual layer value. -/
noncomputable def catalogue : List G :=
  ((((List.range (Fintype.card A + 1)).flatMap fun k =>
    (Finset.univ : Finset (Fin k → A)).toList.map List.ofFn).filter
    (fun u => decide (D.Layer u))).map D.value).dedup

/-- Nothing using overlapping wire sets is admitted to the search space. -/
theorem catalogue_ok : D.Library D.catalogue := by
  intro g
  simp only [catalogue,List.mem_dedup,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨u,⟨_,hu⟩,e⟩
    exact ⟨u,hu,e⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨u,⟨List.mem_flatMap.mpr ⟨u.length,List.mem_range.mpr
      (Nat.lt_succ_of_le (D.length_bound hu)),List.mem_map.mpr
        ⟨u.get,by simp,List.ofFn_get u⟩⟩,hu⟩,rfl⟩

theorem catalogue_nodup : D.catalogue.Nodup := List.nodup_dedup _

variable [DecidableEq G]

/-- Exact nonexistence, including the zero cap and odd caps. -/
theorem failure_iff (U : G) (cap : ℕ) : search D.catalogue U cap = none ↔
    ¬ ∃ w, D.Depth w cap ∧ D.value w = U := by
  rw [search_none,D.feasible_iff D.catalogue_ok]
  simp

/-- Corrected enumeration recovers a circuit minimizing the critical path. -/
theorem minimum {U : G} {cap : ℕ} {w : List G} (h : search D.catalogue U cap = some w) :
    ∃ ls : List (List A), ls.map D.value = w ∧ (∀ u ∈ ls, D.Layer u) ∧
      D.value ls.flatten = U ∧ D.Depth ls.flatten w.length ∧ w.length ≤ cap ∧
      ∀ (v : List A) (d : ℕ), D.Depth v d → D.value v = U → w.length ≤ d :=
  D.realize_optimum D.catalogue_ok (search_optimal h)

end QatlibQuantumCircuits.DepthOpt12.Device
