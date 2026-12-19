module

public import QatlibQuantumCircuits.Papers.Hopps25.Partition
public import QatlibQuantumCircuits.Papers.Hopps25.Control

/-!
# When re-partitioning strictly improves a local optimum
-/

@[expose] public section

namespace QatlibQuantumCircuits.Hopps25.Block

open BinaryCircuit CnotHoles23 Matrix

def single (g : Cnot (Fin 2)) : Piece 2 Unit := ⟨[.cx g],[[g]]⟩
def empty : Piece 2 Unit := ⟨[],[]⟩

theorem single_valid (g : Cnot (Fin 2)) : ValidPiece ⊤ (single g) := by
  refine ⟨?_,rfl⟩
  intro gs hg
  change gs ∈ [[g]] at hg
  obtain rfl := List.mem_singleton.mp hg
  exact ⟨⟨by simp,by simp [Clean],by simp⟩,fun x _ => x.distinct⟩

theorem single_best (g : Cnot (Fin 2)) (s : Bool) : Optimal ⊤ s (single g) (single g) := by
  refine ⟨⟨feasible _ (single_valid g),?_⟩,rfl,incumbent _ (single_valid g)⟩
  intro ls hl
  have hd : 1 ≤ ls.length := by
    by_contra! h
    obtain rfl : ls = [] := List.length_eq_zero_iff.mp (by omega)
    have he : (1 : Mat (Fin 2)) = g.parity := by
      simpa [extractJob,single,circuitParity,cnotList] using hl.2.2.1
    have ha : (1 : Mat (Fin 2)) g.target = (1 : Mat (Fin 2)) g.target + (1 : Mat (Fin 2)) g.control := by
      have he' := g.parity_mul (1 : Mat (Fin 2))
      rw [← he,one_mul] at he'
      exact (congrArg (fun M : Mat (Fin 2) => M g.target) he').trans updateRow_self
    have hz := congrFun ha g.control
    simp [one_apply,g.distinct.symm] at hz
  have hc := hd.trans hl.1.depth_le_count
  cases s
  · exact ⟨hd,fun _ => hc⟩
  · exact ⟨hc,fun _ => hd⟩

def pair (g : Cnot (Fin 2)) := join (single g) (single g)

theorem merge (g : Cnot (Fin 2)) (s : Bool) : Optimal ⊤ s (pair g) empty := by
  have hw : (extractJob ⊤ (pair g)).Realizes empty.word := by
    refine ⟨by simp [empty,cnotList],?_,List.Perm.refl _⟩
    change circuitParity [] * (1 : Mat (Fin 2)) = circuitParity ([g] ++ [g])
    rw [circuitParity_append,show circuitParity [g] = g.parity by simp [circuitParity],g.parity_sq]
    simp [circuitParity]
  refine ⟨⟨⟨by simp [empty,Legal],(accepts_iff ..).mpr ⟨_,rfl,hw⟩⟩,?_⟩,rfl,hw⟩
  intro ls _
  cases s <;> exact ⟨Nat.zero_le _,fun _ => Nat.zero_le _⟩

theorem same_metrics (s : Bool) :
    (pair Control.a).word ≠ (pair Control.b).word ∧
    primary s (pair Control.a).layers = primary s (pair Control.b).layers ∧
    secondary s (pair Control.a).layers = secondary s (pair Control.b).layers ∧
    ∀ g : Cnot (Fin 2), Optimal ⊤ s (single g) (single g) ∧
      Optimal ⊤ s (pair g) empty ∧ primary s empty.layers < primary s (pair g).layers := by
  refine ⟨?_,by cases s <;> rfl,by cases s <;> rfl,fun g =>
    ⟨single_best g s,merge g s,by cases s <;> exact (by decide : (0 : ℕ) < 2)⟩⟩
  intro he
  have e := congrArg (fun w => (cnotList w).map ends) he
  exact (by decide : [(0,1),(0,1)] ≠ ([(1,0),(1,0)] : List (Fin 2 × Fin 2))) e

end QatlibQuantumCircuits.Hopps25.Block
