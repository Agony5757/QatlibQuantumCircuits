module

public import QatlibQuantumCircuits.Papers.Hopps25.TestBits
public import QatlibQuantumCircuits.Papers.Hopps25.Capacity

/-!
# Primary and secondary finite feasibility tests

The count-first secondary test enumerates the possible occupied depths
up to the bound. The correspondence with the corrected gate-to-layer
formulation allows either search space.
-/

@[expose] public section

namespace QatlibQuantumCircuits.Hopps25

open BinaryCircuit

variable {V H : Type*} [Fintype V] [DecidableEq V]

def primary (s : Bool) (ls : Layers V) := if s then ls.flatten.length else ls.length

def secondary (s : Bool) (ls : Layers V) := primary (!s) ls

def limit (s : Bool) (n k : ℕ) := if s then k else k * (n / 2)

theorem bounded {J : Job V H} {ls : Layers V} (h : Solution J false ls) (s : Bool) :
    secondary s ls ≤ limit s (Fintype.card V) (primary s ls) := by
  cases s
  · exact h.1.capacity
  · exact h.1.depth_le_count

variable (J : Job V H) [DecidableRel J.graph.Adj]

def canCount (K d : ℕ) : Bool :=
  decide (∃ l : Fin (d+1), ∃ f : Fin l.val → Cell V,
    checkBits J false (List.ofFn f) = true ∧ count (List.ofFn f) = K)

theorem canCount_iff (K d : ℕ) : canCount J K d = true ↔ ByCount J K d := by
  rw [canCount,decide_eq_true_eq,count_iff]
  constructor
  · rintro ⟨l,f,h,hc⟩
    obtain ⟨ls,hs,he,hk⟩ := (horizon_iff J false l.val K).mp
      ⟨_,(checkBits_iff ..).mp h,List.length_ofFn,hc⟩
    exact ⟨ls,hs,hk,he.le.trans (Nat.le_of_lt_succ l.isLt)⟩
  · rintro ⟨ls,h,rfl,hd⟩
    obtain ⟨hm,hc⟩ := h.encode
    generalize write J.start ls = ts at hm hc
    have hl := hc.cost.1.le.trans hd
    refine ⟨⟨ts.length,Nat.lt_succ_of_le hl⟩,ts.get,?_⟩
    rw [List.ofFn_get]
    exact ⟨(checkBits_iff ..).mpr hm,hc.cost.2⟩

def firstTest (s : Bool) (k : ℕ) : Bool :=
  decide (∃ f : Fin k → Cell V, checkBits J s (List.ofFn f) = true)

theorem firstTest_iff (s : Bool) (k : ℕ) :
    firstTest J s k = true ↔ ∃ ls, Solution J false ls ∧ primary s ls = k := by
  simp only [firstTest,decide_eq_true_eq,checkBits_iff]
  constructor
  · rintro ⟨f,h⟩
    obtain ⟨ls,hm,hl⟩ := h.decode
    refine ⟨ls,⟨hl.1.relax,hl.2⟩,?_⟩
    have he := hm.cost.1.symm.trans List.length_ofFn
    cases s with
    | false => exact he
    | true => exact hl.1.length_eq.symm.trans he
  · rintro ⟨ls,h,rfl⟩
    suffices ∃ ts, Model J s ts ∧ ts.length = primary s ls by
      obtain ⟨ts,hm,he⟩ := this
      rw [← he]
      exact ⟨ts.get,by rw [List.ofFn_get]; exact hm⟩
    cases s with
    | false => exact ⟨_,h.encode.1,h.encode.2.cost.1⟩
    | true => exact ⟨_,h.serial.encode.1,h.serial.encode.2.cost.1.trans (singles_length _)⟩

def secondTest (s : Bool) (k b : ℕ) := if s then canCount J k b else canDepth J k b

theorem secondTest_iff (s : Bool) (k b : ℕ) :
    secondTest J s k b = true ↔
      ∃ ls, Solution J false ls ∧ primary s ls = k ∧ secondary s ls ≤ b := by
  cases s
  · exact (canDepth_iff J k b).trans (depth_iff ..)
  · exact (canCount_iff J k b).trans (count_iff ..)

end QatlibQuantumCircuits.Hopps25
