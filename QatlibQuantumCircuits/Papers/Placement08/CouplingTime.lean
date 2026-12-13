module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring

/-! Arithmetic properties of the placement-dependent gate operating time. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

@[expose] public section

namespace QatlibQuantumCircuits.Placement08

/-- Sum of the gate times when each physical gate is serialized. -/
def serializedTime {P : Type*} (coupling : P → P → ℝ) : List (P × P × ℝ) → ℝ
  | [] => 0
  | (first, last, duration) :: rest => coupling first last * duration + serializedTime coupling rest

/-- A uniform scaling of gate durations scales the entire serialized cost exactly. -/
theorem duration_rescale {P : Type*} (coupling : P → P → ℝ)
    (gates : List (P × P × ℝ)) (scale : ℝ) :
    serializedTime coupling (gates.map fun (a, b, duration) => (a, b, scale * duration)) =
      scale * serializedTime coupling gates := by
  induction gates with
  | nil => simp [serializedTime]
  | cons gate rest ih =>
    obtain ⟨a, b, t⟩ := gate
    simp only [List.map_cons, serializedTime, ih]
    ring

/-- For nonnegative gate duration factors, increasing each coupling time cannot decrease the
serialized cost. -/
theorem coupling_monotone {P : Type*} (before after : P → P → ℝ)
    (gates : List (P × P × ℝ)) (h : ∀ a b, before a b ≤ after a b)
    (ht : ∀ g ∈ gates, 0 ≤ g.2.2) :
    serializedTime before gates ≤ serializedTime after gates := by
  induction gates with
  | nil => exact le_rfl
  | cons gate rest ih =>
    obtain ⟨a, b, duration⟩ := gate
    refine add_le_add (mul_le_mul_of_nonneg_right (h a b) (ht _ List.mem_cons_self)) ?_
    exact ih (fun g hg => ht g (List.mem_cons_of_mem _ hg))

end QatlibQuantumCircuits.Placement08
