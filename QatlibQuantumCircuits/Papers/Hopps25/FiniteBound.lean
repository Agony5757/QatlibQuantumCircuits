module

public import QatlibQuantumCircuits.Papers.Hopps25.Reachability

/-!
# A finite search horizon on arbitrary coupling graphs

Delete repeated prefix matrices on a path to a requested row. Visit
that row, undo the path and finally synthesize the prescribed endpoint.
Connectivity is unnecessary when a witness is already known to exist.
-/

@[expose] public section

namespace QatlibQuantumCircuits.Hopps25

open BinaryCircuit CnotHoles23 Matrix GraphCnot23

variable {V H : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

def matrixCap (n : ℕ) := 2 ^ (n * n)

theorem matrix_card : Fintype.card (Mat V) = matrixCap (Fintype.card V) := by
  exact (Fintype.card_congr (Matrix.of.symm : Mat V ≃ (V → V → F))).trans (by
    simp [matrixCap,F,ZMod.card,pow_mul])

theorem shorten (gs : List (Cnot V)) (h : OnEdges G Finset.univ gs) :
    ∃ us, OnEdges G Finset.univ us ∧ circuitParity us = circuitParity gs ∧
      us.length < matrixCap (Fintype.card V) := by
  let p (i : Fin (gs.length+1)) := circuitParity (gs.take i.val)
  by_cases hi : Function.Injective p
  · have hc := Fintype.card_le_of_injective p hi
    rw [Fintype.card_fin,matrix_card] at hc
    exact ⟨gs,h,rfl,hc⟩
  · have hp : ∃ i j, i < j ∧ p i = p j := by
      unfold Function.Injective at hi
      push Not at hi
      obtain ⟨i,j,he,hn⟩ := hi
      rcases lt_or_gt_of_ne hn with h|h
      · exact ⟨i,j,h,he⟩
      · exact ⟨j,i,h,he.symm⟩
    obtain ⟨i,j,hij,he⟩ := hp
    let us := gs.take i.val ++ gs.drop j.val
    have hl : us.length < gs.length := by
      simp only [us,List.length_append,List.length_take,List.length_drop]
      omega
    have ha : OnEdges G Finset.univ us := by
      apply OnEdges.append
      · exact fun g hg => h g (List.mem_of_mem_take hg)
      · exact fun g hg => h g (List.mem_of_mem_drop hg)
    have eq : circuitParity us = circuitParity gs := by
      unfold p at he
      unfold us
      rw [circuitParity_append,he,
        ← circuitParity_append,List.take_append_drop]
    obtain ⟨vs,hv,hp,hc⟩ := shorten us ha
    exact ⟨vs,hv,hp.trans eq,hc⟩
termination_by gs.length

theorem finite_bound {J : Job V H} {gs : List (Cnot V)} (hs : J.Accepts gs) :
    ∃ us, J.Accepts us ∧ us.length ≤
      (2 * J.terms.length + 1) * matrixCap (Fintype.card V) := by
  obtain ⟨G,A,B,rs⟩ := J
  have h : OnEdges G Finset.univ gs :=
    fun g hg => ⟨Finset.mem_univ _,Finset.mem_univ _,hs.1 g hg⟩
  induction rs with
  | nil =>
    obtain ⟨us,ha,he,hl⟩ := shorten gs h
    exact ⟨us,⟨fun g hg => (ha g hg).2.2,by rw [he]; exact hs.2.1,by simp⟩,by simpa using hl.le⟩
  | cons p rs ih =>
    obtain ⟨vs,hv,hc⟩ := ih ⟨hs.1,hs.2.1,fun q hq => hs.2.2 _ (List.mem_cons_of_mem _ hq)⟩
    obtain ⟨l,t,i,hg,hr⟩ := hs.2.2 p List.mem_cons_self
    have hh : OnEdges G Finset.univ l :=
      fun g hg' => h g (by rw [hg]; exact List.mem_append_left _ hg')
    obtain ⟨ws,ha,he,hl⟩ := shorten l hh
    have hid : circuitParity (ws ++ ws.reverse) = 1 := by
      rw [circuitParity_append,circuitParity_rev_mul]
    refine ⟨(ws ++ ws.reverse) ++ vs,⟨?_,?_,?_⟩,?_⟩
    · intro g hm
      exact (List.mem_append.mp hm).elim (fun he => (ha.append ha.reverse g he).2.2) (hv.1 g)
    · rw [circuitParity_append,hid,mul_one]
      exact hv.2.1
    · intro q hq
      rw [visits_append,hid,one_mul]
      rcases List.mem_cons.mp hq with rfl|hq
      · exact Or.inl ⟨ws,ws.reverse,i,rfl,by rwa [he]⟩
      · exact Or.inr (hv.2.2 q hq)
    · change vs.length ≤ (2 * rs.length + 1) * _ at hc
      change _ ≤ (2 * (p::rs).length + 1) * _
      rw [List.length_append,List.length_append,List.length_reverse,List.length_cons,
        show 2*(rs.length+1)+1 = 2+(2*rs.length+1) by omega,add_mul,two_mul]
      exact Nat.add_le_add (Nat.add_le_add hl.le hl.le) hc

end QatlibQuantumCircuits.Hopps25
