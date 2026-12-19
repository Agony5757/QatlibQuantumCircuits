module

public import QatlibQuantumCircuits.Papers.DepthOpt12.LayerGrowth
public import QatlibQuantumCircuits.Papers.DepthOpt12.OrderedCost
public import QatlibQuantumCircuits.Papers.DepthOpt12.PhaseBoundary

/-!
# A direct width obstruction to the substituted runtime expression

At cap one the ordered search must construct the full depth-one table for
any target missed at depth zero. Even this one table on 2n wires eventually
outgrows a constant times 6^n log₂(6^n).
-/

@[expose] public section

namespace QatlibQuantumCircuits.DepthOpt12.Ordered

open Hardware

theorem one_layer_cost {G : Type*} [Group G] [LinearOrder G] (L : List G)
    (U : G) (h : U ∉ depthSet (allowed L) 0) :
    L.length ≤ (scan L U 1).2 := by
  have h0 : (scan L U 0).1 = none := (probe_none _ _ _).mpr h
  have h1 : L.length ≤ (probe L U 1).2 := by
    simp only [probe,buildWork,show 1-1/2=1 from rfl,pow_one]
    omega
  rw [scan,h0]
  simp only [Nat.zero_add]
  omega

theorem width_cost_failure (C threshold : ℕ) :
    ∃ n ≥ threshold, ∃ U : Space (Ports n), ∀ [_order : LinearOrder (Space (Ports n))],
      C * (6^n * Nat.log 2 (6^n)) < (scan (device (Ports n)).catalogue U 1).2 := by
  obtain ⟨n,hn,h⟩ := exceed_exponential 6 C (threshold+1) (by decide)
  let i : Ports n := .inl ⟨0,by omega⟩
  refine ⟨n,by omega,value (correction i),?_⟩
  intro order
  have hu := (exact_depth_gap i).2.2.2
  calc
    _ ≤ C * (6^n * 6^n) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.log_le_self _ _))
    _ = C * 6^(2*n) := by rw [← pow_add,two_mul]
    _ < _ := h.trans_le (one_layer_cost _ _ hu)

end QatlibQuantumCircuits.DepthOpt12.Ordered
