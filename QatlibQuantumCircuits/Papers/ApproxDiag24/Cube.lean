module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.Site

/-!
# Cube distances and their interpretation on a shared target
-/

@[expose] public section

namespace QatlibQuantumCircuits.ApproxDiag24

variable {V : Type*} [DecidableEq V]

def Neighbor (x y : Mask V) := ∃ i, y = x + atom i

def StepAt (t : V) (x y : Mask V) := ∃ i, i ≠ t ∧ y = x + atom i

theorem Neighbor.symm {x y : Mask V} (h : Neighbor x y) : Neighbor y x := by
  obtain ⟨i,rfl⟩ := h
  exact ⟨i,(cancel_mask ..).symm⟩

theorem StepAt.symm {t : V} {x y : Mask V} (h : StepAt t x y) : StepAt t y x := by
  obtain ⟨i,hi,rfl⟩ := h
  exact ⟨i,hi,(cancel_mask ..).symm⟩

theorem StepAt.keeps {t : V} {x y : Mask V} (h : StepAt t x y) : y t = x t := by
  obtain ⟨i,hi,rfl⟩ := h
  simp [atom_other (Ne.symm hi)]

omit [DecidableEq V] in
theorem solve_delta (x y z : Mask V) : x + z = y ↔ z = x + y := by
  constructor
  · rintro rfl
    rw [← add_assoc,add_self_mask,zero_add]
  · rintro rfl
    rw [← add_assoc,add_self_mask,zero_add]

variable [Fintype V]

def distance (x y : Mask V) := (ones (x+y)).card

theorem ones_delta (l : List V) : ones (delta l) ⊆ l.toFinset := by
  intro i hi
  rw [List.mem_toFinset]
  by_contra hn
  exact zero_ne_one (α := ZMod 2) ((delta_off hn).symm.trans (Finset.mem_filter.mp hi).2)

theorem cost_lower {x y : Mask V} {l : List V} (h : x + delta l = y) :
    distance x y ≤ l.length := by
  rw [distance,← (solve_delta ..).mp h]
  exact (Finset.card_le_card (ones_delta l)).trans (List.toFinset_card_le _)

theorem shortest (t : V) (x y : Mask V) (h : x t = y t) :
    ∃ l : List V, t ∉ l ∧ x + delta l = y ∧ l.length = distance x y := by
  refine ⟨(ones (x+y)).toList,?_,(solve_delta ..).mpr (support_delta _),Finset.length_toList _⟩
  have he : x t + y t = 0 := by rw [h]; exact congrFun (add_self_mask y) t
  simp [ones,he]

theorem one_gate (t : V) (x y : Mask V) : StepAt t x y ↔
    x t = y t ∧ distance x y = 1 := by
  constructor
  · rintro ⟨i,hi,rfl⟩
    refine ⟨by simp [atom_other (Ne.symm hi)],?_⟩
    have h : ones (atom i) = {i} := by
      ext j
      by_cases hj : j=i
      · simp [ones,hj]
      · simp [ones,atom_other hj,hj]
    rw [distance,← add_assoc,add_self_mask,zero_add,h,Finset.card_singleton]
  · rintro ⟨ht,hc⟩
    obtain ⟨l,hl,he,hm⟩ := shortest t x y ht
    obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp (hm.trans hc)
    rw [delta_one] at he
    exact ⟨i,fun h => hl (by simp [h]),he.symm⟩

end QatlibQuantumCircuits.ApproxDiag24
