module

public import QatlibQuantumCircuits.Papers.GraphCnot23.KeyOrder
public import QatlibQuantumCircuits.Papers.GraphCnot23.TargetRows

/-!
# Active edges, previously fixed wires and the dual row operation

Chen et al., arXiv:2310.00592v2, §IV.B. All instructions in a pivot are
supported on the current induced graph. Transposing the inverse word exchanges
control and target without changing the time order.
-/

@[expose] public section

namespace QatlibQuantumCircuits.GraphCnot23

open BinaryCircuit
open scoped Matrix

variable {V : Type*} {G : SimpleGraph V} {s t : Finset V} {gs hs : List (Cnot V)}

/-- Every gate has both endpoints active and follows a physical edge. -/
def OnEdges (G : SimpleGraph V) (s : Finset V) (gs : List (Cnot V)) : Prop :=
  ∀ g ∈ gs, g.control ∈ s ∧ g.target ∈ s ∧ G.Adj g.control g.target

/-- A trace in a smaller active set is valid in the larger set as well. -/
theorem OnEdges.mono (h : OnEdges G s gs) (sub : s ⊆ t) : OnEdges G t gs := by
  intro g hg
  obtain ⟨hc, ht, ha⟩ := h g hg
  exact ⟨sub hc, sub ht, ha⟩

/-- Concatenation preserves the coupling restriction. -/
theorem OnEdges.append (h : OnEdges G s gs) (h' : OnEdges G s hs) :
    OnEdges G s (gs ++ hs) := by
  intro g hg
  exact (List.mem_append.mp hg).elim (h g) (h' g)

/-- Each CNOT is its own inverse on the same physical edge. -/
theorem OnEdges.reverse (h : OnEdges G s gs) : OnEdges G s gs.reverse :=
  fun g hg => h g (List.mem_reverse.mp hg)

/-- Exchange the control and target on an undirected edge. -/
def dual (g : Cnot V) : Cnot V := ⟨g.target, g.control, g.distinct.symm⟩

/-- The dual word uses the same active undirected edges. -/
theorem OnEdges.dual (h : OnEdges G s gs) : OnEdges G s (gs.map GraphCnot23.dual) := by
  intro g hg
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
  obtain ⟨hc, ht, ha⟩ := h f hf
  exact ⟨ht, hc, ha.symm⟩

variable [Fintype V] [DecidableEq V]

local notation "Mat" => Matrix V V (ZMod 2)

private theorem parity_cons (g : Cnot V) (l : List (Cnot V)) :
    circuitParity (g :: l) = circuitParity l * g.parity := by
  simp [circuitParity]

/-- The reversal supplies a two-sided inverse for the entire elimination trace. -/
theorem word_unit (l : List (Cnot V)) : IsUnit (circuitParity l) := by
  exact ⟨⟨_, circuitParity l.reverse, by simpa using circuitParity_rev_mul l.reverse,
    circuitParity_rev_mul l⟩, rfl⟩

/-- A wire outside the active set retains its bit. -/
theorem OnEdges.bit_fixed (h : OnEdges G s gs) {j : V} (hj : j ∉ s) (x : V → ZMod 2) :
    (circuitParity gs *ᵥ x) j = x j := by
  induction gs generalizing x with
  | nil => simp [circuitParity]
  | cons g l ih =>
    have nt : j ≠ g.target := fun he => hj (he.symm ▸ (h g (by simp)).2.1)
    have hl : OnEdges G s l := fun f hf => h f (List.mem_cons_of_mem _ hf)
    rw [parity_cons, ← Matrix.mulVec_mulVec, ih hl, Cnot.parity_mulVec,
      Function.update_of_ne nt]

/-- Gates not controlled by the pivot preserve its unit column, even when
some of them change the pivot row. -/
theorem column_of_no_control {i : V} (h : ∀ g ∈ gs, g.control ≠ i) :
    UnitColumn (circuitParity gs) i := by
  induction gs with
  | nil => simp [circuitParity, UnitColumn]
  | cons g l ih =>
    have hgi : g.control ≠ i := h g (by simp)
    have hg : UnitColumn g.parity i := by
      intro j
      simp [Cnot.parity, Matrix.transvection, hgi]
    have hl := ih (fun f hf => h f (List.mem_cons_of_mem _ hf))
    intro j
    rw [parity_cons, hg.mul_right, hl j]

/-- No active gate can change the already isolated rows or columns. -/
theorem OnEdges.preserve (h : OnEdges G s gs) {M : Mat} (fixed : Isolated M s) :
    Isolated (circuitParity gs * M) s := by
  intro j hj
  obtain ⟨row, col⟩ := fixed j hj
  constructor
  · funext k
    change (circuitParity gs *ᵥ (fun v => M v k)) j = _
    rw [h.bit_fixed hj]
    exact congrFun row k
  · have no : ∀ g ∈ gs, g.control ≠ j :=
      fun g hg e => hj (e ▸ (h g hg).1)
    intro v
    rw [col.mul_right, column_of_no_control no v]

/-- Taking the transpose of the inverse maps column elimination to row selection. -/
theorem dual_parity (l : List (Cnot V)) :
    circuitParity (l.map dual) = (circuitParity l.reverse)ᵀ := by
  induction l with
  | nil => simp [circuitParity]
  | cons g l ih =>
    have hd : (dual g).parity = g.parityᵀ := by
      simp [dual, Cnot.parity, Matrix.transvection]
    rw [List.map_cons, parity_cons, ih, hd, List.reverse_cons, circuitParity_append,
      Matrix.transpose_mul]
    simp [circuitParity]

end QatlibQuantumCircuits.GraphCnot23
