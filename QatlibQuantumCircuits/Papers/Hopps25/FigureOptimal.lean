module

public import QatlibQuantumCircuits.Papers.Hopps25.Figure
public import QatlibQuantumCircuits.Papers.Hopps25.SmallLayers
public import QatlibQuantumCircuits.Papers.Hopps25.Lexicographic

/-!
# Exact minimum for the three-wire path
-/

@[expose] public section

namespace QatlibQuantumCircuits.Hopps25.Figure

open BinaryCircuit CnotHoles23 Exclusion

theorem cover : Covers job.graph (candidates edges) := by
  apply covers_four (by decide)
  change ∀ i j : Q, (i ≠ j ∧ (i = 1 ∨ j = 1)) → (i,j) ∈ edges.map ends
  decide +kernel

set_option maxHeartbeats 800000 in
theorem certificate : test job.goal (candidates edges) 4 4 job.start
    (job.terms.map Prod.snd) = false := by decide +kernel

theorem equal_cost {ls : Layers Q} (h : Solution job false ls) :
    ls.flatten.length = ls.length := by
  have hc := h.1.capacity
  rw [Fintype.card_fin,show (3 : ℕ) / 2 = 1 from rfl,mul_one] at hc
  exact le_antisymm hc h.1.depth_le_count

theorem min_five {ls : Layers Q} (h : Solution job false ls) :
    5 ≤ ls.length ∧ 5 ≤ ls.flatten.length := by
  have he := equal_cost h
  have hn : ¬ ls.length ≤ 4 := fun hl => exclude cover certificate h hl (by omega)
  omega

theorem optimal (s : Bool) : Best job s (singles (cnotList result)) := by
  have hr := (accepts_iff job _).mpr ⟨result,rfl,result_realizes⟩
  refine ⟨hr.serialize false,fun ls hl => ?_⟩
  obtain ⟨hd,hc⟩ := min_five hl
  cases s
  · exact ⟨hd,fun _ => hc⟩
  · exact ⟨hc,fun _ => hd⟩

end QatlibQuantumCircuits.Hopps25.Figure
