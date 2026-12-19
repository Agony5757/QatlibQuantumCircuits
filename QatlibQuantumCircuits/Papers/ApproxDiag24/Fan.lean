module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.Implementation
public import QatlibQuantumCircuits.Papers.ApproxDiag24.Controls

/-!
# Physical CNOTs with a common target

A legal transition toggles one coordinate distinct from the target.
At every prefix the target row still contains its own input coordinate.
-/

@[expose] public section

namespace QatlibQuantumCircuits.ApproxDiag24

open BinaryCircuit Matrix
open Hopps25 (Mat Visits)

variable {V : Type*} [DecidableEq V]

def emit (t i : V) : List (Cnot V) := if h : i ≠ t then [⟨i,t,h⟩] else []

def fan (t : V) (xs : List V) := xs.flatMap (emit t)

@[simp] theorem fan_append (t : V) (l r : List V) : fan t (l++r) = fan t l ++ fan t r :=
  List.flatMap_append

theorem fan_one {t i : V} (h : i ≠ t) : fan t [i] = [⟨i,t,h⟩] := by simp [fan,emit,h]

theorem fan_length {t : V} {xs : List V} (h : t ∉ xs) : (fan t xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    obtain ⟨ht,hx⟩ := not_or.mp (mt List.mem_cons.mpr h)
    change (fan t ([i] ++ xs)).length = _
    rw [fan_append,fan_one (Ne.symm ht),List.length_append,List.length_singleton,List.length_cons,
      ih hx,add_comm]

theorem row_one (i : V) : (1 : Mat V) i = atom i := by
  funext j
  by_cases he : j=i
  · subst j; simp
  · simp [atom_other he,one_apply,Ne.symm he]

variable [Fintype V]

theorem fan_matrix {t : V} {xs : List V} (h : t ∉ xs) (i : V) :
    circuitParity (fan t xs) i = if i = t then atom t + delta xs else atom i := by
  induction xs using List.reverseRecOn generalizing i with
  | nil =>
    change (1 : Mat V) i = _
    rw [row_one,delta_nil,add_zero]
    split <;> simp_all
  | append_singleton l j ih =>
    obtain ⟨hl,hj⟩ := not_or.mp (mt List.mem_append.mpr h)
    have hn : j ≠ t := fun he => hj (by rw [he]; simp)
    let g : Cnot V := ⟨j,t,hn⟩
    rw [fan_append,fan_one hn,circuitParity_append,
      show circuitParity [g] = g.parity by simp [circuitParity],Cnot.parity_mul]
    by_cases hi : i=t
    · subst i
      simp [g,ih hl,hn,add_assoc]
    · simp [g,hi,ih hl]

theorem fan_identity {t : V} {xs : List V} (h : t ∉ xs) (hc : delta xs = 0) :
    circuitParity (fan t xs) = 1 := by
  apply Matrix.ext
  intro i j
  rw [fan_matrix h,row_one,hc,add_zero]
  split
  · rename_i e; rw [e]
  · rfl

theorem fan_visit {t : V} {xs : List V} {r : Mask V} (h : t ∉ xs)
    (hr : Reaches xs r) : Visits 1 (fan t xs) (atom t + r) := by
  obtain ⟨l,k,rfl,rfl⟩ := hr
  have hl : t ∉ l := fun he => h (List.mem_append_left _ he)
  exact ⟨_,_,t,fan_append ..,by simp [fan_matrix hl]⟩

theorem common_target {t : V} {xs : List V} (h : t ∉ xs) :
    circuitParity (fan t xs) t t = 1 := by
  simp [fan_matrix h,delta_off h]

end QatlibQuantumCircuits.ApproxDiag24
