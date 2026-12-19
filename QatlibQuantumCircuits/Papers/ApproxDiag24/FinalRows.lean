module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.Fan
public import QatlibQuantumCircuits.Papers.Hopps25.Lower

/-!
# A closed full-table circuit can leave at most one input row untouched

A target is charged for its final update too. Two untouched inputs
would prevent their sum from appearing as a row of any invertible
intermediate matrix.
-/

@[expose] public section

namespace QatlibQuantumCircuits.ApproxDiag24

open BinaryCircuit Matrix
open Hopps25 (Mat Visits created first_seen)

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem last_seen (A : Mat V) {i : V} {gs : List (Cnot V)}
    (h : ∃ g ∈ gs, i = g.target) : (circuitParity gs * A) i ∈ created A gs := by
  induction gs generalizing A with
  | nil => simp at h
  | cons g gs ih =>
    rw [Hopps25.cons_mul,created,List.mem_cons]
    by_cases hr : ∃ f ∈ gs, i = f.target
    · exact Or.inr (ih _ hr)
    · have hi : i = g.target := by simpa [hr] using h
      have hn : ∀ f ∈ gs, i ≠ f.target := fun f hf he => hr ⟨f,hf,he⟩
      exact Or.inl ((Hopps25.fixed_row _ hn).trans (by rw [hi]))

theorem untouched {gs : List (Cnot V)} (h : circuitParity gs = 1)
    {r : Mask V} (hv : Visits 1 gs r) (hn : r ∉ created 1 gs) :
    ∃ i, (1 : Mat V) i = r ∧ ∀ g ∈ gs, i ≠ g.target := by
  obtain ⟨i,rfl⟩ := (first_seen.mp hv).resolve_right hn
  refine ⟨i,rfl,fun g hg he => hn ?_⟩
  have hm := last_seen (1 : Mat V) ⟨g,hg,he⟩
  rwa [h,one_mul] at hm

omit [Fintype V] in
theorem distinct_sum {i j : V} (hne : i ≠ j) (k : V) :
    (1 : Mat V) k ≠ (1 : Mat V) i + (1 : Mat V) j := by
  intro h
  have hi := congrFun h i
  have hj := congrFun h j
  by_cases hk : k = i
  · simp [hk,one_apply,hne] at hj
  · simp [one_apply,hk,hne.symm] at hi

theorem fixed_sum_impossible {gs : List (Cnot V)} {i j : V}
    (hi : ∀ g ∈ gs, i ≠ g.target) (hj : ∀ g ∈ gs, j ≠ g.target) (hne : i ≠ j) :
    ¬ Visits 1 gs ((1 : Mat V) i + (1 : Mat V) j) := by
  rintro ⟨l,k,r,rfl,h⟩
  have he (s : V) (hs : ∀ g ∈ l ++ k, s ≠ g.target) : circuitParity l s = (1 : Mat V) s := by
    simpa using Hopps25.fixed_row (1 : Mat V) (gs := l)
      (fun g hg => hs g (List.mem_append_left _ hg))
  rw [mul_one,← he i hi,← he j hj] at h
  have hr : circuitParity l * circuitParity l.reverse = 1 :=
    by simpa using circuitParity_rev_mul l.reverse
  have hx (s : V) : circuitParity l s ᵥ* circuitParity l.reverse = (1 : Mat V) s :=
    congrArg (fun M : Mat V => M s) hr
  apply distinct_sum hne r
  rw [← hx r,h,add_vecMul,hx,hx]

theorem full_lower {gs : List (Cnot V)} (h : Ready Finset.univ gs) :
    2^Fintype.card V - 2 ≤ gs.length := by
  let S := (created 1 gs).toFinset
  have hs : (Sᶜ.erase 0).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    simp only [Finset.mem_erase,Finset.mem_compl,S,List.mem_toFinset] at ha hb
    obtain ⟨i,rfl,hi⟩ := untouched h.1 (h.2 a (Finset.mem_univ _) ha.1) ha.2
    obtain ⟨j,rfl,hj⟩ := untouched h.1 (h.2 b (Finset.mem_univ _) hb.1) hb.2
    by_cases he : i = j
    · rw [he]
    have hn : (1 : Mat V) i + (1 : Mat V) j ≠ 0 := by
      intro hz
      have hx := congrFun hz i
      simp [one_apply,Ne.symm he] at hx
    exact False.elim (fixed_sum_impossible hi hj he (h.2 _ (Finset.mem_univ _) hn))
  have hc : Sᶜ.card ≤ 2 := by
    by_cases hm : 0 ∈ Sᶜ
    · have := Finset.card_erase_add_one hm
      omega
    · rw [Finset.erase_eq_of_notMem hm] at hs
      omega
  have hn : S.card ≤ gs.length :=
    (List.toFinset_card_le _).trans_eq (Hopps25.created_length ..)
  rw [Finset.card_compl,mask_card] at hc
  omega

end QatlibQuantumCircuits.ApproxDiag24
