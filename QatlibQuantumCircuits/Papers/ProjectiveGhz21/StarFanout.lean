module

public import Mathlib.Data.ZMod.Basic

/-! # Fanout of the two basis branches in Bell and GHZ preparation

Pires et al., arXiv:2104.13297v1, §3, Figure 4.
Targets are in execution order and each target is visited exactly once.
-/

@[expose] public section

namespace QatlibQuantumCircuits.ProjectiveGhz21

/-- Run the fixed-control CNOTs on distinct targets given in order. -/
def fanout (control : ZMod 2) : List (ZMod 2) → List (ZMod 2)
  | [] => []
  | bit :: rest => (bit + control) :: fanout control rest

/-- The all-zero target register becomes all copies of the seed basis label. -/
theorem fanout_clean (control : ZMod 2) (targets : ℕ) :
    fanout control (List.replicate targets 0) = List.replicate targets control := by
  induction targets with
  | zero => rfl
  | succ targets ih => simp [List.replicate_succ, fanout, ih]

/-- For the two Hadamard seed labels, the target registers become all-zero and
all-one respectively, the two computational-basis branches of the GHZ circuit. -/
theorem ghz_branches (targets : ℕ) :
    (fanout 0 (List.replicate targets 0), fanout 1 (List.replicate targets 0)) =
      (List.replicate targets 0, List.replicate targets 1) := by
  simp only [fanout_clean]

end QatlibQuantumCircuits.ProjectiveGhz21
