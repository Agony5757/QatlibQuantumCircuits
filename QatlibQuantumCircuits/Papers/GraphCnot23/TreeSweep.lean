module

public import QatlibQuantumCircuits.Papers.GraphCnot23.EdgeWords

/-!
# Moving a nonzero binary column to the root by adjacent XORs

Chen et al., arXiv:2310.00592v2, §IV.B, Definition 3. Choose a non-root
key and its parent in the remaining graph. If the key is set, first fill a
zero parent, then clear the key. The parent choices form a rooted spanning
tree in leaf-removal order. The same construction works on a smaller
connected support containing the root and all terminals.
-/

@[expose] public section

namespace QatlibQuantumCircuits.GraphCnot23

open BinaryCircuit
open scoped Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {s : Finset V} {r v p : V}

private theorem eq_one {x : ZMod 2} (h : x ≠ 0) : x = 1 :=
  (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) x h

private theorem clear_key (x : V → ZMod 2) (hv : v ∈ s) (hp : p ∈ s) (edge : G.Adj v p)
    (vr : v ≠ r) :
    ∃ gs : List (Cnot V), OnEdges G s gs ∧ gs.length ≤ 2 ∧
      (circuitParity gs *ᵥ x) v = 0 ∧ (x r = 1 → ∀ g ∈ gs, g.target ≠ r) := by
  let up : Cnot V := ⟨v, p, edge.ne⟩
  let down : Cnot V := ⟨p, v, edge.ne.symm⟩
  have hdown : OnEdges G s [down] := by
    intro g hg
    obtain rfl := List.mem_singleton.mp hg
    exact ⟨hp, hv, edge.symm⟩
  by_cases xv : x v = 0
  · exact ⟨[], by simp [OnEdges], by simp, by simp [circuitParity, xv], by simp⟩
  have hv1 := eq_one xv
  have cancel : (1 : ZMod 2) + 1 = 0 := by decide
  by_cases xp : x p = 0
  · have hup : OnEdges G s [up] := by
      intro g hg
      obtain rfl := List.mem_singleton.mp hg
      exact ⟨hv, hp, edge⟩
    refine ⟨[up, down], hup.append hdown, by simp, ?_, ?_⟩
    · simp [circuitParity, ← Matrix.mulVec_mulVec, Cnot.parity_mulVec, up, down,
        edge.ne, hv1, xp, cancel]
    · intro hr g hg
      have pr : p ≠ r := fun e => zero_ne_one ((xp.symm.trans (congrArg x e)).trans hr)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact pr
      · exact vr
  · refine ⟨[down], hdown, by simp, ?_, ?_⟩
    · simp [circuitParity, Cnot.parity_mulVec, down, hv1, eq_one xp, cancel]
    · intro _ g hg
      obtain rfl := List.mem_singleton.mp hg
      exact vr

private theorem root_bit {gs : List (Cnot V)} (h : ∀ g ∈ gs, g.target ≠ r)
    (x : V → ZMod 2) : (circuitParity gs *ᵥ x) r = x r := by
  induction gs generalizing x with
  | nil => simp [circuitParity]
  | cons g gs ih =>
    have step : circuitParity (g :: gs) = circuitParity gs * g.parity := by
      simp [circuitParity]
    rw [step, ← Matrix.mulVec_mulVec, ih (fun f hf => h f (List.mem_cons_of_mem _ hf)),
      Cnot.parity_mulVec, Function.update_of_ne (h g (by simp)).symm]

omit [Fintype V] in
private theorem single_support (x : V → ZMod 2) (hx : x ≠ 0) (hs : ∀ j ≠ r, x j = 0) :
    x = Pi.single r 1 := by
  have h : x r ≠ 0 := by
    intro hz
    exact hx (funext fun j => if e : j = r then by rw [e]; exact hz else hs j e)
  funext j
  by_cases e : j = r
  · simp [e, eq_one h]
  · simp [e, hs j e]

/-- For any connected active graph, clear a nonzero supported column down
to the prescribed pivot using at most two gates per removed vertex. If the
pivot is already set, the trace never targets it. -/
theorem sweep_to_root (linked : Linked G s) (hr : r ∈ s)
    (x : V → ZMod 2) (hx : x ≠ 0) (support : ∀ j ∉ s, x j = 0) :
    ∃ gs : List (Cnot V), OnEdges G s gs ∧ gs.length ≤ 2 * (s.card - 1) ∧
      circuitParity gs *ᵥ x = Pi.single r 1 ∧ (x r = 1 → ∀ g ∈ gs, g.target ≠ r) := by
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    by_cases hc : 1 < s.card
    · obtain ⟨v, hv, vr, tail, p, hp, edge⟩ := peel_key linked r hc
      obtain ⟨us, hu, lu, hclear, hrule⟩ :=
        clear_key x hv (Finset.mem_of_mem_erase hp) edge vr
      let y := circuitParity us *ᵥ x
      have hy : y ≠ 0 := by
        intro hz
        have hback : circuitParity us.reverse *ᵥ y = x := by
          unfold y
          rw [Matrix.mulVec_mulVec, circuitParity_rev_mul, Matrix.one_mulVec]
        rw [hz, Matrix.mulVec_zero] at hback
        exact hx hback.symm
      have shrunk : ∀ j ∉ s.erase v, y j = 0 := by
        intro j hj
        by_cases e : j = v
        · exact e.symm ▸ hclear
        · have hout : j ∉ s := fun hj' => hj (Finset.mem_erase.mpr ⟨e, hj'⟩)
          exact (hu.bit_fixed hout x).trans (support j hout)
      obtain ⟨ws, hw, lw, he, keep⟩ := ih (s.erase v) (Finset.erase_ssubset hv)
        tail (Finset.mem_erase.mpr ⟨vr.symm, hr⟩) y hy shrunk
      refine ⟨us ++ ws, hu.append (hw.mono (Finset.erase_subset _ _)), ?_, ?_, ?_⟩
      · rw [List.length_append]
        have := Finset.card_erase_add_one hv
        omega
      · rw [circuitParity_append, ← Matrix.mulVec_mulVec]
        exact he
      · intro hx1 g hg
        have hu' := hrule hx1
        have hy1 : y r = 1 := (root_bit hu' x).trans hx1
        exact (List.mem_append.mp hg).elim (hu' g) (keep hy1 g)
    · have hsmall := le_antisymm (Nat.le_of_not_lt hc) (Finset.card_pos.mpr ⟨r, hr⟩)
      obtain ⟨v, he⟩ := Finset.card_eq_one.mp hsmall
      have hv : r = v := Finset.mem_singleton.mp (he ▸ hr)
      have only : ∀ j ≠ r, x j = 0 := by
        intro j hj
        exact support j (by simp [he, ← hv, hj])
      exact ⟨[], by simp [OnEdges], by simp,
        by simpa [circuitParity] using single_support x hx only, by simp⟩

end QatlibQuantumCircuits.GraphCnot23
