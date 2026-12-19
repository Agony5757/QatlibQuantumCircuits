module

public import QatlibQuantumCircuits.Papers.CnotHoles23.Readiness

/-!
# Exact extractibility on a connected active graph

Sweep the supported column to its target. After the sweep, the inverse row
has a one at the pivot and vanishes off the live rows. A second tree word
routes precisely these coefficients without changing the cleared column.
-/

@[expose] public section

namespace QatlibQuantumCircuits.CnotHoles23

open Matrix BinaryCircuit GraphCnot23

variable {V H : Type*} [DecidableEq V] [Fintype V] [DecidableEq H] [Fintype H]
variable {G : SimpleGraph V} {s : Finset V} {e : Frame V H} {P N : Mat (V ⊕ H)} {i : V}

theorem clear_live_column (hc : Linked G s) (hi : i ∈ s) (hin : N*P=1)
    (hr : Ready e s P N (live e i)) :
    ∃ gs : List (Cnot V), OnEdges G s gs ∧ gs.length ≤ 2*(s.card-1) ∧
      UnitColumn (action e gs * P) (live e i) := by
  let x : Bits V := fun j => P (live e j) (live e i)
  have support (j : V) (hj : j ∉ s) : x j = 0 :=
    (hr _ (by rw [live_mem];exact hj)).1
  have hne : x ≠ 0 := by
    intro hz
    have hzero (y : V ⊕ H) : P y (live e i) = 0 := by
      by_cases h : y ∈ active e s
      · obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp h
        exact congrFun hz j
      · exact (hr y h).1
    have h : (N*P) (live e i) (live e i) = 0 := by simp [mul_apply,hzero]
    rw [hin,one_apply_eq] at h
    exact one_ne_zero h
  obtain ⟨gs,edges,bound,he,_⟩ := sweep_to_root hc hi x hne support
  refine ⟨gs,edges,bound,fun y => ?_⟩
  by_cases h : y ∈ active e s
  · obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp h
    change activeRows e (extendRows e (circuitParity gs) * P) j (live e i) = _
    rw [active_update]
    change (circuitParity gs *ᵥ x) j = _
    rw [he]
    by_cases eq : j=i <;> simp [one_apply,eq]
  · rw [(inactive_fixed e edges h).left,(hr y h).1,
      one_apply_ne (show y ≠ live e i from fun he => h (he.symm ▸ (live_mem e s i).mpr hi))]

omit [Fintype H] [Fintype V] in
theorem lifted_column {A : Mat V} (h : UnitColumn A i) (e : Frame V H) :
    UnitColumn (extendRows e A) (live e i) := by
  intro j
  obtain ⟨j,rfl⟩ := e.surjective j
  unfold UnitColumn at h
  cases j <;> simp [extendRows,live,h,one_apply]

theorem clear_live_row (hc : Linked G s) (hin : N*P=1)
    (hr : Ready e s P N (live e i)) (hcol : UnitColumn P (live e i)) :
    ∃ gs : List (Cnot V), OnEdges G s gs ∧ gs.length ≤ 2*(s.card-1) ∧
      Fixed (action e gs * P) (live e i) := by
  let y : Bits V := fun j => N (live e i) (live e j)
  have pivot : y i = 1 := by
    change N _ _ = _
    rw [← hcol.mul_right N,hin,one_apply_eq]
  have support (j : V) (hj : j ∉ s) : y j = 0 :=
    (hr _ (by rw [live_mem];exact hj)).2
  obtain ⟨gs,edges,bound,hrow,hu⟩ := route_row hc pivot support
  have he : action e gs (live e i) = N (live e i) := by
    funext a
    obtain ⟨a,rfl⟩ := e.surjective a
    cases a with
    | inl j => exact (live_entry e _ i j).trans (congrFun hrow j)
    | inr h => exact (live_saved e _ i h).trans (hr _ (saved_out e s h)).2.symm
  refine ⟨gs,edges,bound,?_,fun j => (hcol.mul_right _ j).trans (lifted_column hu e j)⟩
  funext j
  exact (show (action e gs * P) (live e i) j = (N*P) (live e i) j by
    simp only [mul_apply,he]).trans (by rw [hin])

theorem extractible_iff (hc : Linked G s) (hi : i ∈ s) (h₁ : P*N=1) (h₂ : N*P=1) :
    Ready e s P N (live e i) ↔
    ∃ gs : List (Cnot V), OnEdges G s gs ∧ gs.length ≤ 4*(s.card-1) ∧
      Fixed (action e gs * P) (live e i) := by
  constructor
  · intro hr
    obtain ⟨gs,eg,lg,hcol⟩ := clear_live_column hc hi h₂ hr
    have h : (N * action e gs.reverse) * (action e gs * P) = 1 := by
      rw [Matrix.mul_assoc,← Matrix.mul_assoc (action e gs.reverse),
        (reverse_action e gs).1,one_mul,h₂]
    obtain ⟨us,eu,lu,hf⟩ := clear_live_row hc h (ready_update hr eg) hcol
    exact ⟨gs++us,eg.append eu,by rw [List.length_append];omega,
      by rw [action_append,Matrix.mul_assoc];exact hf⟩
  · rintro ⟨gs,hg,_,hf⟩
    exact ready_necessary h₁ h₂ ((live_mem _ _ _).mpr hi) hg hf

end QatlibQuantumCircuits.CnotHoles23
