module

public import QatlibQuantumCircuits.Papers.Hopps25.Lower
public import QatlibQuantumCircuits.Papers.Hopps25.Lexicographic
public import QatlibQuantumCircuits.Papers.Hopps25.SmallLayers

/-!
# Why the number of terms is not a general lower bound

Two distinct new rows fit in one layer. An initial row costs no gate.
The failure-only return of Algorithm 1 also misses a zero optimum.
-/

@[expose] public section

namespace QatlibQuantumCircuits.Hopps25.StartingPoint

open BinaryCircuit CnotHoles23 Matrix

def initial : Job (Fin 1) Unit := ⟨⊤,1,1,[((),(1 : Mat (Fin 1)) 0)]⟩

theorem free : Solution initial false [] := by
  refine ⟨by simp [Legal],by simp,by simp [initial,circuitParity],?_⟩
  intro p hp
  obtain rfl : p = ((),(1 : Mat (Fin 1)) 0) := by simpa [initial] using hp
  exact visits_first _ _ 0

theorem count_start : ∃ ls, Solution initial false ls ∧
    ls.flatten.length < initial.terms.length ∧ (newRows initial).card = 0 :=
  ⟨[],free,by decide,(count_bound free.2).antisymm (Nat.zero_le _)⟩

abbrev Q := Fin 4
def a : Cnot Q := ⟨0,1,by decide⟩
def b : Cnot Q := ⟨2,3,by decide⟩
def goal : Mat Q := !![1,0,0,0;1,1,0,0;0,0,1,0;0,0,1,1]
def parallel : Job Q Bool := ⟨⊤,1,goal,[(false,goal 1),(true,goal 3)]⟩

theorem realized : Solution parallel false [[a,b]] := by
  have he : circuitParity [a,b] * (1 : Mat Q) = goal := by rw [← Check.rows_eq]; decide +kernel
  have hl : Legal parallel.graph false [[a,b]] := by
    intro gs hg
    obtain rfl := List.mem_singleton.mp hg
    exact ⟨⟨by simp,List.pairwise_cons.mpr
      ⟨by simp only [List.mem_singleton,forall_eq]; decide +kernel,by simp⟩,by simp⟩,fun g _ => g.distinct⟩
  refine ⟨hl,hl.flatten_edges,he,?_⟩
  intro p hp
  have h (i : Q) : Visits parallel.start [[a,b]].flatten (goal i) :=
    ⟨[a,b],[],i,rfl,congrArg (fun M : Mat Q => M i) he⟩
  simp only [parallel,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · exact h 1
  · exact h 3

theorem distinct : (newRows parallel).card = 2 := by decide +kernel

theorem depth_start : ∃ ls, Solution parallel false ls ∧ ls.length < parallel.terms.length ∧
    ls.length < (newRows parallel).card := by
  exact ⟨[[a,b]],realized,by decide,by rw [distinct]; decide⟩

instance : DecidableRel initial.graph.Adj :=
  inferInstanceAs (DecidableRel (⊤ : SimpleGraph (Fin 1)).Adj)

theorem zero_case (s : Bool) (n : ℕ) :
    (¬ ∃ i ≤ n, secondTest initial s 0 i = false) ∧ solve initial s n = some (0,0) := by
  have h : secondTest initial s 0 0 = true :=
    (secondTest_iff ..).mpr ⟨[],free,by cases s <;> rfl,by cases s <;> exact le_rfl⟩
  obtain ⟨ls,hl,he⟩ := solves initial s free (n := n)
    (by cases s <;> exact Nat.zero_le _)
  have hm := (hl.2 [] free).1
  have hn : primary s ls = 0 := by simpa [primary] using hm
  have hb := (hl.2 [] free).2 (by simpa [primary] using hn)
  have hs : secondary s ls = 0 := by simpa [secondary,primary] using hb
  exact ⟨(Search.no_failure (raise_bound initial s 0) h n).1,by rwa [hn,hs] at he⟩

end QatlibQuantumCircuits.Hopps25.StartingPoint
