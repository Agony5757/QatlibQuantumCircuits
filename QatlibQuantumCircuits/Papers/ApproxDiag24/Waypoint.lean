module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.Tour

/-!
# Unavoidable control cost of visiting two prescribed rows
-/

@[expose] public section

namespace QatlibQuantumCircuits.ApproxDiag24

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem distance_symm (x y : Mask V) : distance x y = distance y x := by
  rw [distance,distance,add_comm]

theorem waypoint (t : V) (x : Mask V) {y : Mask V} {l : List (Mask V)} (hy : y ∈ l) :
    distance x y + distance y (atom t) ≤ charge t x l := by
  induction l generalizing x with
  | nil => contradiction
  | cons z l ih =>
    rw [charge]
    rcases List.mem_cons.mp hy with rfl|hy
    · exact Nat.add_le_add_left (charge_lower ..) _
    · have h := ih z hy
      have he := distance_triangle x z y
      omega

theorem two_waypoints (t : V) {a b : Mask V} {l : List (Mask V)} (ha : a ∈ l) (hb : b ∈ l) :
    distance (atom t) a + distance a b + distance b (atom t) ≤ charge t (atom t) l := by
  suffices ∀ x, distance x a + distance a b + distance b (atom t) ≤ charge t x l ∨
                distance x b + distance b a + distance a (atom t) ≤ charge t x l by
    rcases this (atom t) with he|he
    · exact he
    · rw [distance_symm (atom t) b,distance_symm b a,distance_symm a (atom t)] at he
      omega
  induction l with
  | nil => contradiction
  | cons z l ih =>
    intro x
    rw [charge]
    rw [List.mem_cons] at ha hb
    rcases ha with rfl|ha <;> rcases hb with rfl|hb
    · left
      rw [distance_self,add_zero]
      exact Nat.add_le_add_left (charge_lower ..) _
    · left
      rw [add_assoc]
      exact Nat.add_le_add_left (waypoint t a hb) _
    · right
      rw [add_assoc]
      exact Nat.add_le_add_left (waypoint t b ha) _
    · rcases ih ha hb z with he|he
      · left
        have := distance_triangle x z a
        omega
      · right
        have := distance_triangle x z b
        omega

end QatlibQuantumCircuits.ApproxDiag24
