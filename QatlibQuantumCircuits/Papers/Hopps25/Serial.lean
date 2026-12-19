module

public import QatlibQuantumCircuits.Papers.Hopps25.Correspondence

/-!
# Serialization and both resource coordinates
-/

@[expose] public section

namespace QatlibQuantumCircuits.Hopps25

open BinaryCircuit CnotHoles23

variable {V H : Type*} {G : SimpleGraph V} {s : Bool} {ls : Layers V}

def singles (gs : List (Cnot V)) : Layers V := gs.map fun g => [g]

@[simp] theorem singles_length (gs : List (Cnot V)) : (singles gs).length = gs.length := by
  simp [singles]

@[simp] theorem singles_flat (gs : List (Cnot V)) : (singles gs).flatten = gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih => exact congrArg (g :: ·) ih

theorem Legal.depth_le_count (h : Legal G s ls) : ls.length ≤ ls.flatten.length := by
  induction ls with
  | nil => exact le_rfl
  | cons gs ls ih =>
    obtain ⟨⟨ho,_⟩,hl⟩ := (legal_cons ..).mp h
    have hx := List.length_pos_iff.mpr ho.1
    have hy := ih hl
    rw [List.length_cons,List.flatten_cons,List.length_append]
    omega

theorem Legal.length_eq (h : Legal G true ls) : ls.length = ls.flatten.length := by
  induction ls with
  | nil => rfl
  | cons gs ls ih =>
    obtain ⟨⟨ho,_⟩,hl⟩ := (legal_cons ..).mp h
    rw [List.length_cons,List.flatten_cons,List.length_append,ho.2.2 rfl,ih hl,Nat.add_comm]

theorem Legal.relax (h : Legal G s ls) : Legal G false ls :=
  fun gs hg => ⟨⟨(h gs hg).1.1,(h gs hg).1.2.1,by simp⟩,(h gs hg).2⟩

variable [Fintype V] [DecidableEq V] {J : Job V H} {gs : List (Cnot V)}

theorem Job.Accepts.serialize (h : J.Accepts gs) (s : Bool) : Solution J s (singles gs) := by
  refine ⟨?_,by rwa [singles_flat]⟩
  intro us hu
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hu
  exact ⟨⟨by simp,by simp [Clean],fun _ => rfl⟩,by simpa using h.1 g hg⟩

theorem Solution.serial (h : Solution J s ls) : Solution J true (singles ls.flatten) :=
  h.2.serialize true

theorem serial_horizon (J : Job V H) (K : ℕ) :
    (∃ ts, Model J true ts ∧ ts.length = K) ↔ ∃ gs, J.Accepts gs ∧ gs.length = K := by
  constructor
  · rintro ⟨ts,h,rfl⟩
    obtain ⟨ls,hm,hs⟩ := h.decode
    exact ⟨_,hs.2,(hm.cost.1.trans hs.1.length_eq).symm⟩
  · rintro ⟨gs,h,rfl⟩
    obtain ⟨hm,hc⟩ := (h.serialize true).encode
    exact ⟨_,hm,hc.cost.1.trans (singles_length _)⟩

theorem graph_horizon (J : Job V H) (s : Bool) (K c : ℕ) :
    (∃ ts, Model J s ts ∧ ts.length = K ∧ count ts ≤ c) ↔
    ∃ ls w, Legal J.graph s ls ∧ ls.length = K ∧ ls.flatten.length ≤ c ∧
      cnotList w = ls.flatten ∧ J.Realizes w := by
  constructor
  · rintro ⟨ts,h,rfl,hl⟩
    obtain ⟨ls,hm,hs⟩ := h.decode
    obtain ⟨w,he,hw⟩ := (accepts_iff ..).mp hs.2
    exact ⟨ls,w,hs.1,hm.cost.1.symm,hm.cost.2.symm.le.trans hl,he,hw⟩
  · rintro ⟨ls,w,hl,rfl,hc,he,hw⟩
    have hs : Solution J s ls := ⟨hl,(accepts_iff ..).mpr ⟨w,he,hw⟩⟩
    exact ⟨_,hs.encode.1,hs.encode.2.cost.1,hs.encode.2.cost.2.le.trans hc⟩

end QatlibQuantumCircuits.Hopps25
