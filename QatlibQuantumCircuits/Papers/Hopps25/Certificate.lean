module

public import QatlibQuantumCircuits.Papers.Hopps25.Segments

/-!
# Exact correspondence for the repaired D and L constraints
-/

@[expose] public section

namespace QatlibQuantumCircuits.Hopps25.Level

open BinaryCircuit

variable {V : Type*} {K d : ℕ}

def marked (f : Fin K → Fin K) (g : Fin K → Cnot V) : List (Tag V) :=
  List.ofFn fun i => ((f i).val,g i)

theorem marked_flat (f : Fin K → Fin K) (g : Fin K → Cnot V) :
    (marked f g).map Prod.snd = List.ofFn g := by simp [marked,Function.comp_def]

theorem labeled_iff (f : Fin K → Fin K) (g : Fin K → Cnot V) :
    Labeled d (marked f g) ↔ Monotone f ∧ Separate f g ∧ Bound (oneHot f) d := by
  rw [Labeled,marked,List.pairwise_ofFn,bound_iff]
  constructor
  · rintro ⟨h,hb⟩
    refine ⟨?_,?_,fun k => hb _ (List.mem_ofFn.mpr ⟨k,rfl⟩)⟩
    · intro i j hij
      rcases hij.eq_or_lt with rfl|hij
      · exact le_rfl
      · exact (h hij).1
    · intro i j hn he
      rcases lt_or_gt_of_ne hn with hj|hj
      · exact (h hj).2 (congrArg Fin.val he)
      · exact ((h hj).2 (congrArg Fin.val he.symm)).symm
  · rintro ⟨hm,hs,hb⟩
    refine ⟨fun i j hij => ⟨hm hij.le,fun he => hs i j hij.ne (Fin.ext he)⟩,?_⟩
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact hb i

def Certified (g : Fin K → Cnot V) (d : ℕ) :=
  ∃ (f : Fin K → Fin K) (L : Fin K → Mask V),
    Unique (oneHot f) ∧ Next (oneHot f) ∧ Corrected (oneHot f) ∧ Presence f g L ∧
    (∀ l, Matching (L l)) ∧ OncePerEdge f g ∧ Bound (oneHot f) d

theorem certified_iff [DecidableEq V] (g : Fin K → Cnot V) :
    Certified g d ↔ ∃ f, Labeled d (marked f g) := by
  constructor
  · rintro ⟨f,L,_,_,hc,hp,hm,ho,hb⟩
    exact ⟨f,(labeled_iff ..).mpr ⟨(ordered_iff _).mp ((corrected_iff _).mp hc),
      hp.corrected.mp ⟨hm,ho⟩,hb⟩⟩
  · rintro ⟨f,hf⟩
    obtain ⟨hm,hs,hb⟩ := (labeled_iff ..).mp hf
    have hp := present f g
    obtain ⟨ha,ho⟩ := hp.corrected.mpr hs
    exact ⟨f,_,by intro k; simp [oneHot],monotone_next hm,
      (corrected_iff _).mpr ((ordered_iff _).mpr hm),hp,ha,ho,hb⟩

theorem mark_of_list {g : Fin K → Cnot V} (xs : List (Tag V))
    (he : xs.map Prod.snd = List.ofFn g) (hb : ∀ x ∈ xs, x.1 < K) :
    ∃ f, marked f g = xs := by
  have hn : xs.length = K := by simpa using congrArg List.length he
  let f : Fin K → Fin K := fun i =>
    ⟨xs[i.val]'(by omega) |>.1, hb _ (List.getElem_mem (l := xs) (n := i.val) (by omega))⟩
  refine ⟨f,?_⟩
  unfold marked
  apply List.ext_getElem
  · simp [hn]
  · intro i hi hx
    have h : i < K := by omega
    have eg := congrArg (fun l => l[i]?) he
    rw [List.getElem?_eq_getElem (by simp [hx]),List.getElem?_eq_getElem (by simpa using h),
      List.getElem_map,List.getElem_ofFn] at eg
    rw [List.getElem_ofFn]
    exact Prod.ext rfl (Option.some.inj eg).symm

theorem grouping [DecidableEq V] (g : Fin K → Cnot V) :
    Certified g d ↔ ∃ ls, ls.flatten = List.ofFn g ∧ Packed ls ∧ ls.length ≤ d := by
  rw [certified_iff]
  constructor
  · rintro ⟨f,h⟩
    obtain ⟨ls,he,hp,hd⟩ := unpack h
    exact ⟨ls,he.trans (marked_flat ..),hp,hd⟩
  · rintro ⟨ls,he,hp,hd⟩
    have hl : Legal ⊤ false ls := fun gs hg =>
      ⟨⟨(hp gs hg).1,(hp gs hg).2,by simp⟩,fun a _ => a.distinct⟩
    have hc := hl.depth_le_count
    rw [he,List.length_ofFn] at hc
    have hb : ∀ z ∈ stamp 0 ls, z.1 < ls.length :=
      fun z hz => by simpa using (stamp_range hz).2
    obtain ⟨f,hf⟩ := mark_of_list _ ((stamp_flat ls 0).trans he)
      (fun z hz => (hb z hz).trans_le hc)
    exact ⟨f,by rw [hf]; exact ⟨stamp_order ls hp 0,fun z hz => (hb z hz).trans_le hd⟩⟩

end QatlibQuantumCircuits.Hopps25.Level
