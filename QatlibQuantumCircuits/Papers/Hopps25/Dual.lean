module

public import QatlibQuantumCircuits.Papers.Hopps25.Certificate

/-!
# Cost pairs recognized by the two secondary encodings
-/

@[expose] public section

namespace QatlibQuantumCircuits.Hopps25

open BinaryCircuit CnotHoles23 Level

variable {V H : Type*} [Fintype V] [DecidableEq V]

def ByCount (J : Job V H) (K d : ℕ) :=
  ∃ (g : Fin K → Cnot V) (ts : Assignment V), Model J true ts ∧
    Mirrors ts (singles (List.ofFn g)) ∧ Certified g d

def ByDepth (J : Job V H) (K c : ℕ) :=
  ∃ ts, Model J false ts ∧ ts.length = K ∧ count ts ≤ c

theorem serial_word_iff (J : Job V H) (gs : List (Cnot V)) :
    (∃ ts, Model J true ts ∧ Mirrors ts (singles gs)) ↔ J.Accepts gs := by
  constructor
  · rintro ⟨ts,ha,hm⟩
    obtain ⟨hl,hg,hv⟩ := hm.read ha.1
    have hs : J.Accepts (singles gs).flatten :=
      ⟨hl.flatten_edges,hg,fun p hp => (hv _).mp (ha.2 p hp)⟩
    simpa using hs
  · intro h
    exact ⟨_,(h.serialize true).encode⟩

theorem count_iff (J : Job V H) (K d : ℕ) :
    ByCount J K d ↔ ∃ ls, Solution J false ls ∧ ls.flatten.length = K ∧ ls.length ≤ d := by
  constructor
  · rintro ⟨g,ts,h,hm,hc⟩
    obtain ⟨ls,he,hp,hd⟩ := (grouping g).mp hc
    have ha : J.Accepts ls.flatten := he.symm ▸ (serial_word_iff ..).mp ⟨ts,h,hm⟩
    refine ⟨ls,⟨?_,ha⟩,by rw [he,List.length_ofFn],hd⟩
    exact fun gs hg => ⟨⟨(hp gs hg).1,(hp gs hg).2,by simp⟩,
      fun f hf => ha.1 f (List.mem_flatten.mpr ⟨gs,hg,hf⟩)⟩
  · rintro ⟨ls,h,rfl,hd⟩
    have ha : J.Accepts (List.ofFn ls.flatten.get) := by rw [List.ofFn_get]; exact h.2
    obtain ⟨ts,hv,hm⟩ := (serial_word_iff ..).mpr ha
    exact ⟨ls.flatten.get,ts,hv,hm,(grouping _).mpr ⟨ls,(List.ofFn_get _).symm,
      fun gs hg => ⟨(h.1 gs hg).1.1,(h.1 gs hg).1.2.1⟩,hd⟩⟩

theorem depth_iff (J : Job V H) (K c : ℕ) :
    ByDepth J K c ↔ ∃ ls, Solution J false ls ∧ ls.length = K ∧ ls.flatten.length ≤ c := by
  constructor
  · rintro ⟨ts,h,rfl,hc⟩
    obtain ⟨ls,hm,hs⟩ := h.decode
    exact ⟨ls,hs,hm.cost.1.symm,hm.cost.2.symm.le.trans hc⟩
  · rintro ⟨ls,h,rfl,hc⟩
    exact ⟨_,h.encode.1,h.encode.2.cost.1,h.encode.2.cost.2.le.trans hc⟩

theorem compatible (J : Job V H) (c d : ℕ) :
    (∃ k ≤ c, ByCount J k d) ↔ ∃ l ≤ d, ByDepth J l c := by
  simp only [count_iff,depth_iff]
  constructor
  · rintro ⟨_,hc,ls,h,rfl,hd⟩
    exact ⟨_,hd,ls,h,rfl,hc⟩
  · rintro ⟨_,hd,ls,h,rfl,hc⟩
    exact ⟨_,hc,ls,h,rfl,hd⟩

end QatlibQuantumCircuits.Hopps25
