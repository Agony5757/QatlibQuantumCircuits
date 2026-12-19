module

public import QatlibQuantumCircuits.Papers.ExactCT14.Words
public import QatlibQuantumCircuits.Papers.ExactCT14.IntegralUnitary

/-!
# Reduction at exponent zero

The remaining indices form a finite set. A phase and an optional exchange
fix one more row. Neither operation touches a row fixed earlier. Each stage
uses at most eight letters and no Hadamards.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ExactCT14

open Matrix

/-- The subalphabet used at level zero. -/
def Plain {ι : Type*} : Elem ι → Prop
  | .phase _ | .swap .. => True
  | .had .. => False

variable {ι : Type*} [DecidableEq ι]

/-- Do not insert a degenerate two-level instruction. -/
def exchange (i j : ι) : List (Elem ι) := if h : i = j then [] else [.swap i j h]

variable [Fintype ι] {U : Matrix ι ι ℂ}

theorem exchange_mul (i j : ι) (U : Matrix ι ι ℂ) (x l : ι) :
    (product (exchange i j) * U) x l = U (Equiv.swap i j x) l := by
  by_cases h : i = j
  · subst j; simp [exchange]
  · simp [exchange,h,Elem.mat_mul,Elem.act,Equiv.swap_apply_def]
    split_ifs <;> rfl

private theorem phase_fix (m : ℕ) (h : m < 8) :
    ∃ n ≤ 7, ζ^n * ζ^m = 1 := by
  by_cases e : m = 0
  · exact ⟨0, by decide, by simp [e]⟩
  · exact ⟨8-m,by omega, by rw [← pow_add, Nat.sub_add_cancel h.le, phase_eight]⟩

private theorem row_at_pivot (hu : U ∈ unitaryGroup ι ℂ) (h : HasExp 0 U) (i j : ι)
    (nz : U j i ≠ 0) {l : ι} (hl : l ≠ i) : U j l = 0 := by
  obtain ⟨x,_,hx⟩ := integral_row hu h j
  have hi : i = x := by_contra fun hne => nz (hx i hne)
  exact hx l (hi ▸ hl)

private theorem fix_one (hu : U ∈ unitaryGroup ι ℂ) (h : HasExp 0 U)
    (s : Finset ι) (fixed : ∀ x ∉ s, ∀ l, U x l = (1 : Matrix ι ι ℂ) x l)
    (i : ι) (hi : i ∈ s) :
    ∃ w : List (Elem ι), w.length ≤ 8 ∧ (∀ g ∈ w, Plain g) ∧ HasExp 0 (product w * U) ∧
      ∀ x ∉ s.erase i, ∀ l, (product w * U) x l = (1 : Matrix ι ι ℂ) x l := by
  obtain ⟨j,⟨m,hm,e⟩,_⟩ := integral_column hu h i
  obtain ⟨n,hn,en⟩ := phase_fix m hm
  have nz : U j i ≠ 0 := by
    intro hz
    rw [← e,hz,mul_zero] at en
    exact zero_ne_one en
  have hj : j ∈ s := by
    by_contra hj
    have ne : j ≠ i := by rintro rfl; contradiction
    exact nz ((fixed j hj i).trans (by simp [one_apply,ne]))
  let w := List.replicate n (Elem.phase i) ++ exchange i j
  refine ⟨w,?_,?_,?_,?_⟩
  · have le : (exchange i j).length ≤ 1 := by unfold exchange; split <;> simp
    simp only [w,List.length_append,List.length_replicate]
    omega
  · intro g hg
    rcases List.mem_append.mp hg with hg|hg
    · obtain rfl := (List.mem_replicate.mp hg).2
      trivial
    · unfold exchange at hg
      split at hg
      · contradiction
      · simp only [List.mem_singleton] at hg
        subst g; trivial
  · intro x l
    simp only [w,product_append,Matrix.mul_assoc,phase_times,exchange_mul,pow_zero,one_mul]
    have hm' (a : ι) : U a l ∈ cyclo := by simpa using h a l
    split
    · exact cyclo.mul_mem (cyclo.pow_mem phase_mem _) (hm' _)
    · exact hm' _
  · intro x hx l
    simp only [w,product_append,Matrix.mul_assoc,phase_times,exchange_mul]
    by_cases hxi : x = i
    · subst x
      rw [ite_eq_left rfl, Equiv.swap_apply_left, one_apply]
      by_cases hl : l = i
      · subst l; rw [e,en,ite_eq_left rfl]
      · rw [row_at_pivot hu h i j nz hl, mul_zero, ite_eq_right (Ne.symm hl)]
    · have hxs : x ∉ s := fun hxs => hx (Finset.mem_erase.mpr ⟨hxi,hxs⟩)
      have hxj : x ≠ j := by rintro rfl; contradiction
      rw [ite_eq_right hxi, Equiv.swap_apply_of_ne_of_ne hxi hxj, fixed x hxs]

private theorem reduce_rest (s : Finset ι) (hu : U ∈ unitaryGroup ι ℂ) (h : HasExp 0 U)
    (fixed : ∀ x ∉ s, ∀ l, U x l = (1 : Matrix ι ι ℂ) x l) :
    ∃ w : List (Elem ι), w.length ≤ 8*s.card ∧ (∀ g ∈ w, Plain g) ∧ product w * U = 1 := by
  induction s using Finset.strongInductionOn generalizing U with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨i,hi⟩ := hs
      obtain ⟨w,hw,wp,we,wf⟩ := fix_one hu h s fixed i hi
      obtain ⟨v,hv,vp,ve⟩ := ih _ (Finset.erase_ssubset hi)
        ((unitaryGroup ι ℂ).mul_mem (product_unitary w) hu) we wf
      refine ⟨v++w,?_,?_,?_⟩
      · rw [List.length_append]
        rw [Finset.card_erase_of_mem hi] at hv
        have hp := Finset.card_pos.mpr (show s.Nonempty from ⟨i,hi⟩)
        omega
      · intro g hg
        exact (List.mem_append.mp hg).elim (vp g) (wp g)
      · rw [product_append,Matrix.mul_assoc,ve]
    · refine ⟨[],by simp,by simp,?_⟩
      rw [product_nil,one_mul]
      exact Matrix.ext fun i j => fixed i (fun hi => hs ⟨i,hi⟩) j

/-- Lemma 8 with an explicit bound valid in every finite dimension. -/
theorem base_reduction (hu : U ∈ unitaryGroup ι ℂ) (h : HasExp 0 U) :
    ∃ w : List (Elem ι), w.length ≤ 8 * Fintype.card ι ∧ (∀ g ∈ w, Plain g) ∧
      product w * U = 1 := by
  simpa only [Finset.card_univ] using reduce_rest Finset.univ hu h (by simp)

end QatlibQuantumCircuits.ExactCT14
