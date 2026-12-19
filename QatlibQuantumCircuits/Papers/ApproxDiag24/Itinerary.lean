module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.Cube
public import QatlibQuantumCircuits.Papers.ApproxDiag24.FixedSite

/-!
# Ordered visits to arbitrary Walsh rows in one target subcube

A route includes the cost of returning from the last row to the
original coordinate, even when the requested list is empty.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ApproxDiag24

open BinaryCircuit CnotHoles23 Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

def move (x y : Mask V) := (ones (x+y)).toList

theorem move_delta (x y : Mask V) : delta (move x y) = x+y := support_delta _

omit [DecidableEq V] in
theorem move_length (x y : Mask V) : (move x y).length = distance x y :=
  Finset.length_toList _

omit [DecidableEq V] in
theorem move_off {x y : Mask V} {t : V} (h : x t = y t) : t ∉ move x y := by
  have he : x t + y t = 0 := by rw [h]; exact congrFun (add_self_mask y) t
  simp [move,ones,he]

def charge (t : V) : Mask V → List (Mask V) → ℕ
  | x,[] => distance x (atom t)
  | x,y::ys => distance x y + charge t y ys

def controls (t : V) : Mask V → List (Mask V) → List V
  | x,[] => move x (atom t)
  | x,y::ys => move x y ++ controls t y ys

def guide (t : V) : Mask V → List (Mask V) → Word V (Mask V)
  | x,[] => block (fan t (move x (atom t)))
  | x,y::ys => block (fan t (move x y)) ++ .hole t y :: guide t y ys

theorem guide_gates (t : V) (x : Mask V) (ys : List (Mask V)) :
    cnotList (guide t x ys) = fan t (controls t x ys) := by
  induction ys generalizing x with
  | nil => exact cnotList_block _
  | cons y ys ih =>
    rw [guide,cnotList_append,cnotList_block,controls,fan_append,← ih]
    rfl

theorem route_length (t : V) (x : Mask V) (ys : List (Mask V)) :
    (controls t x ys).length = charge t x ys := by
  induction ys generalizing x with
  | nil => exact move_length _ _
  | cons y ys ih => rw [controls,charge,List.length_append,move_length,ih]

theorem route_delta (t : V) (x : Mask V) (ys : List (Mask V)) :
    delta (controls t x ys) = x + atom t := by
  induction ys generalizing x with
  | nil => exact move_delta _ _
  | cons y ys ih =>
    rw [controls,delta_append,move_delta,ih,← add_assoc,cancel_mask]

def Compatible (t : V) (ys : List (Mask V)) := ∀ y ∈ ys, y t = 1

theorem route_off {t : V} {x : Mask V} {ys : List (Mask V)} (h : x t = 1)
    (hy : Compatible t ys) : t ∉ controls t x ys := by
  induction ys generalizing x with
  | nil => exact move_off (h.trans (atom_self t).symm)
  | cons y ys ih =>
    have he := hy y List.mem_cons_self
    rw [controls,List.mem_append,not_or]
    exact ⟨move_off (h.trans he.symm),ih he (fun z hz => hy z (List.mem_cons_of_mem _ hz))⟩

theorem guide_end {t : V} {ys : List (Mask V)} (h : Compatible t ys) :
    circuitParity (cnotList (guide t (atom t) ys)) = 1 := by
  rw [guide_gates]
  exact fan_identity (route_off (atom_self t) h) (by rw [route_delta,add_self_mask])

theorem guide_count {t : V} {ys : List (Mask V)} (h : Compatible t ys) :
    (cnotList (guide t (atom t) ys)).length = charge t (atom t) ys := by
  rw [guide_gates,fan_length (route_off (atom_self t) h),route_length]

end QatlibQuantumCircuits.ApproxDiag24
