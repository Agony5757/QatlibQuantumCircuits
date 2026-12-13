module

public import Mathlib.Data.Bool.Basic

/-! # Unbounded fan-out on a computational-basis label

Takahashi, Tani and Kunihiro, arXiv:0910.2530v1, introduction and gate definition.
-/

@[expose] public section

namespace QatlibQuantumCircuits.FanoutAdder09

/-- The source wire is retained and each target is XORed with it. -/
def fanout {I : Type*} (input : Bool × (I → Bool)) : Bool × (I → Bool) :=
  (input.1, fun i => Bool.xor (input.2 i) input.1)

/-- A clean target register receives a copy of the source on every
basis label, while the original control remains available. -/
theorem clean_fanout {I : Type*} (b : Bool) :
    fanout (b, fun _ : I => false) = (b, fun _ : I => b) := by
  cases b <;> rfl

/-- For arbitrary initial targets, the same fan-out uncomputes the update. -/
theorem fanout_involutive {I : Type*} (input : Bool × (I → Bool)) :
    fanout (fanout input) = input := by
  rcases input with ⟨b, target⟩
  unfold fanout
  simp

end QatlibQuantumCircuits.FanoutAdder09
