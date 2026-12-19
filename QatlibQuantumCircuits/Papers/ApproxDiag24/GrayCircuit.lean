module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.Fan
public import QatlibQuantumCircuits.Papers.ApproxDiag24.Gray

/-!
# Closing one subcube per possible target

The first nonzero coordinate in a chosen wire order determines the
target. This partitions the nonconstant Walsh characters with no ancillas.
-/

@[expose] public section

namespace QatlibQuantumCircuits.ApproxDiag24

open BinaryCircuit Matrix
open Hopps25 (Mat Visits)

variable {V : Type*} [DecidableEq V]

def allRows : List V → List (Cnot V)
  | [] => []
  | t::l => fan t (cycle l) ++ allRows l

omit [DecidableEq V] in
theorem stay_out {t : V} {l : List V} (h : t ∉ l) : t ∉ cycle l :=
  fun hm => h (cycle_controls.mp hm)

theorem all_length {l : List V} (hn : l.Nodup) : (allRows l).length = 2^l.length - 2 := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    obtain ⟨ht,hl⟩ := List.nodup_cons.mp hn
    rw [allRows,List.length_append,fan_length (stay_out ht),ih hl]
    cases l with
    | nil => rfl
    | cons i l =>
      simp only [cycle_length,List.length_cons]
      rw [pow_succ _ (l.length+1)]
      have hx : 2 ≤ 2^(l.length+1) := by
        rw [pow_succ]
        have : (0 : ℕ) < 2^l.length := by positivity
        omega
      omega

variable [Fintype V]

theorem closed_fan {t : V} {l : List V} (h : t ∉ l) :
    circuitParity (fan t (cycle l)) = 1 := fan_identity (stay_out h) (closed l)

theorem all_closed {l : List V} (h : l.Nodup) : circuitParity (allRows l) = 1 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp h
    rw [allRows,circuitParity_append,closed_fan hi,ih hl,one_mul]

theorem all_visit {l : List V} (h : l.Nodup) {r : Mask V}
    (hr : supported l r) (hne : r ≠ 0) : Visits 1 (allRows l) r := by
  induction l with
  | nil => exact False.elim (hne (funext fun i => hr i (by simp)))
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp h
    rw [allRows,Hopps25.visits_append,closed_fan hi,one_mul]
    rcases binary (r i) with hz|hz
    · exact Or.inr (ih hl (supported_tail hr hz))
    · have hv := fan_visit (stay_out hi) (cycle_reaches (clear_support hr hz))
      rw [add_comm (atom i),cancel_mask] at hv
      exact Or.inl hv

end QatlibQuantumCircuits.ApproxDiag24
