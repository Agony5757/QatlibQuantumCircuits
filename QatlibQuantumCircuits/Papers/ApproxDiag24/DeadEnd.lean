module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.SliceError
public import QatlibQuantumCircuits.Papers.ApproxDiag24.Priority
public import QatlibQuantumCircuits.Papers.ApproxDiag24.Fallback

/-!
# Boundary cases of the three selection loops
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ApproxDiag24.SliceError

open QatlibQuantumCircuits.ApproxDiag24.Path

def trapped : List Row := [0,a,b,c,![0,1,1],![0,0,1],d]

theorem trapped_valid : Valid Neighbor trapped ∧ x ∉ trapped := by
  simp only [Valid,trapped,List.isChain_cons_cons,Neighbor,List.isChain_singleton]
  decide +kernel

theorem no_neighbor : ¬ ∃ y, y ∉ trapped ∧ Adjacent Neighbor trapped y := by
  rintro ⟨y,hy,z,hz,i,rfl⟩
  have he : z = d := by simpa [trapped] using hz.symm
  subst z
  exact hy ((show ∀ j, d + atom j ∈ trapped by decide +kernel) i)

theorem no_progress :
    trapped.length < Fintype.card Row ∧
    adjusted Neighbor (fun _ => True) (fun _ => 1/4) (1/10)
      (score 3 distance (fun _ => 1/4) (1/10)) trapped = none := by
  refine ⟨by decide +kernel,?_⟩
  rw [stuck]
  constructor
  · rintro ⟨_,h,_⟩
    norm_num at h
  constructor
  · rintro ⟨_,h,_⟩
    norm_num at h
  · rintro ⟨i,_,_,⟨hn,ha,_⟩,_⟩
    exact no_neighbor ⟨i,hn,ha⟩

/-- Two adjacent vertices in the scan, first inactive and then active.
Breaking at the first empty partial candidate list misses the latter. -/
def scanWeight (s : Row) : ℝ := if s = x then 3/4 else 1/4

theorem premature :
    Adjacent Neighbor [0] a ∧ ¬ Active scanWeight 0 [0] a ∧
    Available Neighbor scanWeight 0 [0] x ∧
    (∀ v ∈ [a], ¬ Available Neighbor scanWeight 0 [0] v) := by
  have hn : ¬ Active scanWeight 0 [0] a := by
    rw [Active,scanWeight,ite_eq_right (by decide +kernel : a ≠ x)]
    norm_num
  refine ⟨⟨0,rfl,?_⟩,hn,⟨?_,0,rfl,?_⟩,?_⟩
  · unfold Neighbor; decide +kernel
  · exact ⟨by decide +kernel,by norm_num [scanWeight]⟩
  · unfold Neighbor; decide +kernel
  · intro v hv
    obtain rfl := List.mem_singleton.mp hv
    exact fun h => hn h.1

/-- With C=0 a successful relaxed step reaches the cap two. A further
append is still possible and overshoots that cap. -/
theorem overshoot :
    (¬ ∃ v, Available Neighbor (fun _ : Row => 1/2) 0 [0] v) ∧
    Best (fun _ => (1:ℝ)/2) (Available Neighbor (fun _ => 1/2) (1/10) [0]) a ∧
    Valid Neighbor [0,a] ∧ [0,a].length = 0+2 ∧
    Append Neighbor [0,a] b [0,a,b] ∧ 0+2 < [0,a,b].length := by
  refine ⟨?_,⟨⟨⟨by decide +kernel,by norm_num⟩,0,rfl,?_⟩,fun _ _ => le_rfl⟩,?_,rfl,
    ⟨by decide +kernel,⟨a,rfl,?_⟩,rfl⟩,by decide⟩
  · rintro ⟨_,⟨_,h⟩,_⟩
    norm_num at h
  · unfold Neighbor; decide +kernel
  · simp only [Valid,List.isChain_cons_cons,Neighbor,List.isChain_singleton]; decide +kernel
  · unfold Neighbor; decide +kernel

theorem unrealizable_cap :
    ¬ ∃ l : List Row, Valid Neighbor l ∧ l.length = 7 + 2 := by
  rintro ⟨l,h,hl⟩
  have hle := vertex_cap h
  rw [hl] at hle
  exact (by decide +kernel : ¬ (7+2 ≤ Fintype.card Row)) hle

end QatlibQuantumCircuits.ApproxDiag24.SliceError
