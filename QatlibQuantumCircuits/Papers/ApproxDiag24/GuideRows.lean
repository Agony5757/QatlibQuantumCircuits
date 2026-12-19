module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.Itinerary

/-!
# Correct placement in the prescribed order
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ApproxDiag24

open BinaryCircuit CnotHoles23 Matrix
open Hopps25 (records table)

variable {V : Type*} [Fintype V] [DecidableEq V]

def current (t : V) (x : Mask V) : Mat V := (1 : Mat V).updateRow t x

omit [Fintype V] in
theorem current_start (t : V) : current t (atom t) = 1 := by
  rw [current,← row_one,updateRow_eq_self]

theorem current_move {t : V} (x : Mask V) {l : List V} (hl : t ∉ l) :
    circuitParity (fan t l) * current t x = current t (x + delta l) := by
  induction l using List.reverseRecOn with
  | nil => simp [fan,circuitParity]
  | append_singleton l j ih =>
    obtain ⟨hl,hj⟩ := not_or.mp (mt List.mem_append.mpr hl)
    have hn : j ≠ t := fun h => hj (by simp [h])
    let g : Cnot V := ⟨j,t,hn⟩
    rw [fan_append,fan_one hn,circuitParity_append,mul_assoc,ih hl,
      show circuitParity [g] = g.parity by simp [circuitParity],Cnot.parity_mul]
    simp [current,g,hn,row_one,add_assoc]

theorem guide_records {t : V} {x : Mask V} {ys : List (Mask V)} (h : x t = 1)
    (hy : Compatible t ys) : records (guide t x ys) (current t x) = table id ys := by
  induction ys generalizing x with
  | nil => exact records_block _ _
  | cons y ys ih =>
    have he := hy y List.mem_cons_self
    have ht : Compatible t ys := fun z hz => hy z (List.mem_cons_of_mem _ hz)
    rw [guide,Hopps25.record_append,records_block,cnotList_block,current_move x
        (move_off (h.trans he.symm)),(solve_delta ..).mpr (move_delta ..),List.nil_append,records,ih he ht]
    simp [table,current]

def selectedRows (ys : List (Mask V)) := insert (0 : Mask V) ys.toFinset

theorem guide_realizes {t : V} {ys : List (Mask V)} (h : Compatible t ys) (hn : ys.Nodup) :
    (job (selectedRows ys)).Realizes (guide t (atom t) ys) := by
  have hz : 0 ∉ ys.toFinset := by
    intro hm
    exact zero_ne_one (α := ZMod 2) (h _ (List.mem_toFinset.mp hm))
  refine ⟨fun g _ => g.distinct,by simp [job,guide_end h],?_⟩
  change (records _ 1).Perm (table id ((selectedRows ys).erase 0).toList)
  rw [← current_start t,guide_records (atom_self t) h,selectedRows,Finset.erase_insert hz]
  exact (List.toFinset_toList hn).symm.map _

theorem guided {n : ℕ} {t : Fin n} {ys : List (Mask (Fin n))} (h : Compatible t ys)
    (hn : ys.Nodup) :
    Built (selectedRows ys) (guide t (atom t) ys) ∧
      (cnotList (guide t (atom t) ys)).length = charge t (atom t) ys := by
  have hr := guide_realizes h hn
  exact ⟨⟨hr,fun a => ⟨(circuit_cost hr a).1,(circuit_cost hr a).2.1,
    (circuit_cost hr a).2.2,execute hr a⟩⟩,guide_count h⟩

end QatlibQuantumCircuits.ApproxDiag24
