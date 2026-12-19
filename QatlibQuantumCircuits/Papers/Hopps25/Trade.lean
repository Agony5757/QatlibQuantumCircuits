module

public import QatlibQuantumCircuits.Papers.Hopps25.TradeCheck
public import QatlibQuantumCircuits.Papers.Hopps25.Lexicographic

/-!
# Strict separation of count and depth on one instance

The two Pareto points are (4,4) and (5,3) in count-depth order. This is
a genuine conflict even after optimizing how the gates are layered.
-/

@[expose] public section

namespace QatlibQuantumCircuits.Hopps25.Trade

open BinaryCircuit CnotHoles23 Exclusion

def short : Layers Q := [[a],[b],[c],[a]]
def fast : Layers Q := [[a,d],[b],[a,d]]

theorem linear_map : goal = !![1,0,0,0;0,1,0,0;1,1,1,0;1,1,0,1] := by decide +kernel

theorem step_legal (g : Cnot Q) (h : g ∈ [a,b,c,d]) : job.graph.Adj g.control g.target := by
  exact ⟨g.distinct, Or.inl (List.mem_map_of_mem (List.mem_append_left _ h))⟩

theorem short_ok : Solution job false short := by
  have hl : Legal job.graph false short := by
    have ha := step_legal a (by simp)
    have hb := step_legal b (by simp)
    have hc := step_legal c (by simp)
    simp [Legal,short,LayerOK,Clean,ha,hb,hc]
  exact ⟨hl,hl.flatten_edges,(Check.rows_eq _ _).symm,by simp [job]⟩

theorem fast_ok : Solution job false fast := by
  have hl : Legal job.graph false fast := by
    have ha := step_legal a (by simp)
    have hb := step_legal b (by simp)
    have hd := step_legal d (by simp)
    have hap : Apart a d := by decide +kernel
    simp [Legal,fast,LayerOK,Clean,ha,hb,hd,hap]
  refine ⟨hl,hl.flatten_edges,?_,by simp [job]⟩
  rw [← Check.rows_eq]
  decide +kernel

theorem counts : short.flatten.length = 4 ∧ short.length = 4 ∧
    fast.flatten.length = 5 ∧ fast.length = 3 := by decide +kernel

theorem lower {ls : Layers Q} (h : Solution job false ls) :
    4 ≤ ls.flatten.length ∧ 3 ≤ ls.length := by
  have h1 := h.1.depth_le_count
  have h2 := h.1.capacity
  rw [Fintype.card_fin] at h2
  have h3 := incompatible h
  omega

theorem count_first : Best job true short := by
  refine ⟨short_ok,fun ls hl => ⟨(lower hl).1,?_⟩⟩
  change 4 = ls.flatten.length → 4 ≤ ls.length
  have := incompatible hl
  omega

theorem depth_first : Best job false fast := by
  refine ⟨fast_ok,fun ls hl => ⟨(lower hl).2,?_⟩⟩
  change 3 = ls.length → 5 ≤ ls.flatten.length
  have := incompatible hl
  omega

theorem conflict : ¬ ∃ ls, Best job true ls ∧ Best job false ls := by
  rintro ⟨ls,hc,hd⟩
  exact exclude cover certificate hc.1 (hd.2 fast fast_ok).1 (hc.2 short short_ok).1

end QatlibQuantumCircuits.Hopps25.Trade
