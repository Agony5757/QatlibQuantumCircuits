module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.Fan

/-!
# Exposing a nonzero row on a prescribed rotation site

An accumulation target inside the requested support costs one gate per
other support bit. Two more CNOTs suffice to move the row elsewhere.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ApproxDiag24

open BinaryCircuit Matrix Finset
open Hopps25 (Mat)

variable {V : Type*} [Fintype V] [DecidableEq V]

def ones (r : Mask V) := univ.filter fun i => r i = 1

theorem support_delta (r : Mask V) : delta (ones r).toList = r := by
  rw [delta,← List.sum_toFinset _ (nodup_toList _),toList_toFinset]
  funext i
  rw [Finset.sum_apply]
  have he (j : V) : atom j i = if j = i then 1 else 0 := by
    by_cases h : j=i
    · simp [h]
    · simp [atom_other (Ne.symm h),h]
  simp only [he]
  rcases binary (r i) with hi|hi <;> simp [ones,hi]

theorem accumulate {r : Mask V} {t : V} (ht : r t = 1) :
    ∃ gs : List (Cnot V), circuitParity gs t = r ∧ gs.length + 1 = (ones r).card := by
  let l := ((ones r).erase t).toList
  have hn : t ∉ l := by simp [l]
  have hm : t ∈ ones r := by simp [ones,ht]
  refine ⟨fan t l,?_,by rw [fan_length hn,length_toList,card_erase_add_one hm]⟩
  simp only [fan_matrix hn,↓reduceIte]
  have hd : atom t + delta l = delta (ones r).toList := by
    simp only [l,delta,← List.sum_toFinset _ (nodup_toList _),toList_toFinset]
    exact add_sum_erase _ _ hm
  rw [hd,support_delta]

theorem move_site {i t : V} (h : t ≠ i) (gs : List (Cnot V)) :
    circuitParity (gs ++ [⟨t,i,h⟩,⟨i,t,h.symm⟩]) t = circuitParity gs i := by
  let a : Cnot V := ⟨t,i,h⟩
  let b : Cnot V := ⟨i,t,h.symm⟩
  change circuitParity (gs ++ ([a] ++ [b])) t = _
  rw [circuitParity_append,circuitParity_append,mul_assoc,
    show circuitParity [a] = a.parity by simp [circuitParity],
    show circuitParity [b] = b.parity by simp [circuitParity],Cnot.parity_mul,Cnot.parity_mul]
  change ((circuitParity gs).updateRow i (_ + _)).updateRow t _ t = _
  simp [a,b,h]
  rw [add_comm (circuitParity gs i),← add_assoc,add_self_mask,zero_add]

theorem any_site (t : V) {r : Mask V} (hr : r ≠ 0) :
    ∃ gs : List (Cnot V), circuitParity gs t = r ∧ gs.length ≤ Fintype.card V + 1 := by
  obtain ⟨i,hi⟩ : ∃ i, r i ≠ 0 := Function.ne_iff.mp hr
  obtain ⟨gs,he,hl⟩ := accumulate ((binary _).resolve_left hi)
  have hc := card_le_univ (ones r)
  by_cases h : t=i
  · exact ⟨gs,by rwa [h],by omega⟩
  exact ⟨_,(move_site h gs).trans he,by simp; omega⟩

/-- A single accumulation target cannot by itself reach a different basis row. -/
theorem missing_target {t j : V} (h : t ≠ j) {l : List V} (hl : t ∉ l) :
    circuitParity (fan t l) t ≠ atom j := by
  intro he
  have hm := congrFun he t
  rw [common_target hl,atom_other h] at hm
  exact one_ne_zero hm

end QatlibQuantumCircuits.ApproxDiag24
