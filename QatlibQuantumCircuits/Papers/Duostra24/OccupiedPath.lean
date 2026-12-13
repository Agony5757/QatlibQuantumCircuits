module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.List.Basic

/-! Dynamic occupied times on a sequence of SWAP edges. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

@[expose] public section

namespace QatlibQuantumCircuits.Duostra24

/-- Along a chosen path each next SWAP waits for both its current and next vertices. -/
def arrival (swapTime : ℕ) : List ℕ → ℕ → ℕ
  | [], start => start
  | occupied :: rest, start => arrival swapTime rest (max start occupied + swapTime)

/-- Even with arbitrary finite occupation constraints the completion time is at least the
starting time plus the length times the swap duration. -/
theorem arrival_length_lower (swapTime : ℕ) (occupied : List ℕ) (start : ℕ) :
    start + occupied.length * swapTime ≤ arrival swapTime occupied start := by
  induction occupied generalizing start with
  | nil => simp [arrival]
  | cons now rest ih =>
    have hmax := le_max_left start now
    have hrec := ih (max start now + swapTime)
    simp only [arrival, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- When all vertices are initially available, that lower bound is exact. -/
theorem arrival_unblocked (swapTime : ℕ) (occupied : List ℕ) (start : ℕ)
    (h : ∀ now ∈ occupied, now ≤ start) :
    arrival swapTime occupied start = start + occupied.length * swapTime := by
  induction occupied generalizing start with
  | nil => simp [arrival]
  | cons now rest ih =>
    have hnow := h now List.mem_cons_self
    have hrest : ∀ p ∈ rest, p ≤ start + swapTime :=
      fun p hp => Nat.le_trans (h p (List.mem_cons_of_mem _ hp)) (Nat.le_add_right _ _)
    simp only [arrival, max_eq_left hnow, ih (start + swapTime) hrest, List.length_cons,
      Nat.add_mul, Nat.one_mul]
    omega

end QatlibQuantumCircuits.Duostra24
