module

public import Mathlib.Data.ZMod.Basic

/-! Basis action of the adder shift on a periodic one-dimensional walk. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

@[expose] public section

namespace QatlibQuantumCircuits.AdderWalk21

/-- In the one-dimensional periodic walk the coin selects the direction. -/
def shift (n : ℕ) (coin : Bool) (site : ZMod n) : ZMod n :=
  if coin then site - 1 else site + 1

/-- For every cyclic register position, reversing the coin after a shift restores the
position. -/
theorem reverse_shift (n : ℕ) (coin : Bool) (site : ZMod n) :
    shift n (!coin) (shift n coin site) = site := by
  cases coin <;> simp [shift]

/-- Repeated shifts under an unchanged coin equal translation by the signed step count in the
cyclic register. -/
theorem constant_coin_steps (n : ℕ) (coin : Bool) (count : ℕ) (site : ZMod n) :
    (shift n coin)^[count] site = site + (count : ZMod n) * (if coin then -1 else 1) := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [Function.iterate_succ_apply', ih, Nat.cast_succ, add_mul, ← add_assoc]
    cases coin <;> simp [shift, sub_eq_add_neg]

end QatlibQuantumCircuits.AdderWalk21
