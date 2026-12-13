module

public import QatlibQuantumCircuits.Papers.FanoutAdder09.BasisFanout

/-! # Reset and broadcast of a walker chirality label

arXiv:2204.08709v3, Eqs. (3.6)–(3.8) and (3.14).
-/

@[expose] public section

namespace QatlibQuantumCircuits.DirectedWalk22

/-- Reset the known common input chirality, then set all output
chiralities using the next address bit without changing it. -/
def reencode {I : Type*} (old next : Bool) (walkers : I → Bool) : Bool × (I → Bool) :=
  FanoutAdder09.fanout (next, fun i => Bool.xor (walkers i) old)

/-- If all walkers start in the known old chirality, the next address
bit becomes their common new chirality. -/
theorem common_chirality {I : Type*} (old next : Bool) :
    reencode old next (fun _ : I => old) = (next, fun _ : I => next) := by
  unfold reencode
  simp only [Bool.xor_self]
  exact FanoutAdder09.clean_fanout next

/-- Undoing the same encoder recovers any basis walker labels. -/
theorem reencode_twice {I : Type*} (old next : Bool) (walkers : I → Bool) :
    reencode old next (reencode old next walkers).2 = (next, walkers) := by
  unfold reencode FanoutAdder09.fanout
  cases old <;> cases next <;> simp

end QatlibQuantumCircuits.DirectedWalk22
