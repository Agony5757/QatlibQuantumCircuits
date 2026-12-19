module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.GuideRows

/-!
# Exact cost at fixed order and the extra return edge
-/

@[expose] public section

namespace QatlibQuantumCircuits.ApproxDiag24

variable {V : Type*} [DecidableEq V]

/-- A split of the physical control sequence at the prescribed rotation sites. -/
def Follows (t : V) : Mask V → List (Mask V) → List V → Prop
  | x,[],l => x + delta l = atom t
  | x,y::ys,l =>
    ∃ p r, l = p++r ∧ x + delta p = y ∧ Follows t y ys r

variable [Fintype V]

theorem cheapest {t : V} {x : Mask V} {ys : List (Mask V)} {l : List V}
    (h : Follows t x ys l) : charge t x ys ≤ l.length := by
  induction ys generalizing x l with
  | nil => exact cost_lower h
  | cons y ys ih =>
    obtain ⟨p,k,rfl,he,hk⟩ := h
    rw [charge,List.length_append]
    exact Nat.add_le_add (cost_lower he) (ih hk)

theorem follows (t : V) (x : Mask V) (ys : List (Mask V)) :
    Follows t x ys (controls t x ys) := by
  induction ys generalizing x with
  | nil => exact (solve_delta ..).mpr (move_delta ..)
  | cons y ys ih => exact ⟨_,_,rfl,(solve_delta ..).mpr (move_delta ..),ih _⟩

theorem optimal_charge {t : V} {x : Mask V} {ys : List (Mask V)}
    (h : x t = 1) (hy : Compatible t ys) :
    IsLeast {c | ∃ l, t ∉ l ∧ Follows t x ys l ∧ l.length = c} (charge t x ys) :=
  ⟨⟨_,route_off h hy,follows ..,route_length ..⟩,fun _ ⟨_,_,he,hc⟩ => (cheapest he).trans_eq hc⟩

omit [DecidableEq V] in
@[simp] theorem distance_self (x : Mask V) : distance x x = 0 := by
  rw [distance,add_self_mask]
  simp [ones]

theorem distance_triangle (x y z : Mask V) : distance x z ≤ distance x y + distance y z := by
  have he : x + delta (move x y ++ move y z) = z := by
    rw [delta_append,← add_assoc,(solve_delta ..).mpr (move_delta ..),(solve_delta ..).mpr (move_delta ..)]
  simpa only [List.length_append,move_length] using cost_lower he

theorem charge_lower (t : V) (x : Mask V) (l : List (Mask V)) :
    distance x (atom t) ≤ charge t x l := by
  induction l generalizing x with
  | nil => exact le_rfl
  | cons y l ih => exact (distance_triangle ..).trans (Nat.add_le_add_left (ih _) _)

theorem charge_prefix (t : V) (x : Mask V) (l r : List (Mask V)) :
    charge t x l ≤ charge t x (l++r) := by
  induction l generalizing x with
  | nil => exact charge_lower ..
  | cons y l ih => exact Nat.add_le_add_left (ih _) _

theorem chain_charge {t : V} {x z : Mask V} {l : List (Mask V)}
    (hc : (x::l).IsChain (StepAt t)) (he : (x::l).getLast? = some z) :
    charge t x l = l.length + distance z (atom t) := by
  induction l generalizing x with
  | nil =>
    obtain rfl : x = z := by simpa using he
    simp [charge]
  | cons y l ih =>
    obtain ⟨hs,ht⟩ := List.isChain_cons_cons.mp hc
    rw [charge,(one_gate ..).mp hs |>.2,ih ht (by simpa using he),List.length_cons]
    omega

theorem open_orbit {t : V} {xs : List V} (h : t ∉ xs) (hne : delta xs ≠ 0) :
    BinaryCircuit.circuitParity (fan t xs) ≠ 1 := by
  intro he
  have hi := congrArg (fun M : Hopps25.Mat V => M t) he
  simp only [fan_matrix h,↓reduceIte,row_one] at hi
  exact hne (add_left_cancel (hi.trans (add_zero _).symm))

end QatlibQuantumCircuits.ApproxDiag24
