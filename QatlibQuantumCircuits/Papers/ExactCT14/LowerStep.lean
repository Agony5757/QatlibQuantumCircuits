module

public import QatlibQuantumCircuits.Papers.ExactCT14.FourSlots
public import QatlibQuantumCircuits.Papers.ExactCT14.Rotate

/-!
# A concrete step at fixed scale

An admissible move on the residue array acts on genuine rows of the unitary
matrix. For transposed arrays the same product in reverse order acts from
the right. Each step uses at most three T phases and one two-level Hadamard.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ExactCT14.Four

open Matrix

variable {ι : Type*} {U : Matrix ι ι ℂ} {k : ℕ}

/-- The fixed-scale descent measure on actual matrices. -/
def level (e : ι ↪ S) (k : ℕ) (U : Matrix ι ι ℂ) := height (low (pad e (digits k U)))

theorem level_transpose (e : ι ↪ S) (k : ℕ) (U : Matrix ι ι ℂ) :
    level e k Uᵀ = level e k U := by
  change height (low (pad e (Function.swap (digits k U)))) = _
  rw [pad_transpose]
  exact height_transpose _

variable [Fintype ι] [DecidableEq ι]

private theorem from_rows (e : ι ↪ S) (h : HasExp k U)
    (m : CanMove (pad e (digits k U))) :
    ∃ w : List (Elem ι), w.length ≤ 4 ∧ HasExp k (product w * U) ∧
      level e k (product w * U) < level e k U := by
  obtain ⟨u,v,b,c,huv,⟨l,hl⟩,hr,hd⟩ := m
  have hv := (hr l).1.symm.trans hl
  obtain ⟨i,rfl⟩ := active_row hl
  obtain ⟨j,rfl⟩ := active_row hv
  have hij : i ≠ j := fun he => huv (congrArg e he)
  let V := product (rotate i j hij b c) * U
  have step (x y : ι) := rotate_entry h i j hij b c x y
    (by simpa only [pad_at] using (hr (e y)).1)
    (by simpa only [pad_at] using (hr (e y)).2)
  refine ⟨_,rotate_length i j hij b c,fun x y => (step x y).1,?_⟩
  have eq : low (pad e (digits k V)) = after (pad e (digits k U)) (e i) (e j) b c := by
    funext x y
    by_cases hx : x ∈ Set.range e
    · obtain ⟨x,rfl⟩ := hx
      by_cases hy : y ∈ Set.range e
      · obtain ⟨y,rfl⟩ := hy
        simp only [low,after,output,pad_at,e.injective.eq_iff]
        exact (step x y).2
      · simp [low,after,output,pad_col hy]
    · have hxi : x ≠ e i := fun he => hx ⟨i,he.symm⟩
      have hxj : x ≠ e j := fun he => hx ⟨j,he.symm⟩
      simp [low,after,hxi,hxj,pad_row hx]
  change height (low (pad e (digits k V))) < _
  rw [eq]
  exact hd

/-- A strict decrease, with the resulting left and right factors displayed. -/
theorem step (e : ι ↪ S) (hu : U ∈ unitaryGroup ι ℂ) (h : HasExp k U) (hk : 2 ≤ k)
    (ne : ¬ ∀ i j, (pad e (digits k U) i j).a = 0) :
    ∃ w v : List (Elem ι), w.length + v.length ≤ 4 ∧
      HasExp k (product w * U * product v) ∧
      level e k (product w * U * product v) < level e k U := by
  obtain hrow|hcol := decrease (conditions_of_unitary e hu h hk) ne
  · obtain ⟨w,hw,he,hg⟩ := from_rows e h hrow
    exact ⟨w,[],by simp [hw,he,hg]⟩
  · rw [← pad_transpose] at hcol
    obtain ⟨w,hw,he,hg⟩ := from_rows e h.transpose hcol
    refine ⟨[],w.reverse,by simpa,?_,?_⟩
    · simpa only [product_nil,one_mul,product_reverse,transpose_mul,transpose_transpose]
        using he.transpose
    · rw [product_nil,one_mul,product_reverse]
      rw [← level_transpose e k (product w * Uᵀ),transpose_mul,transpose_transpose,
        level_transpose] at hg
      exact hg

/-- Only five positive heights are attainable on a unitary residue. -/
def stages (n : ℕ) : ℕ :=
  if n < 8 then 0 else if n < 16 then 1 else if n < 17 then 2 else if n < 25 then 3
  else if n < 33 then 4 else 5

theorem stages_le (n : ℕ) : stages n ≤ 5 := by unfold stages; split_ifs <;> decide

private theorem stage_drop {r : Residues} (h : Conditions r) (ne : ¬ ∀ i j, (r i j).a = 0)
    {m : ℕ} (hm : m < height (low r)) : stages m < stages (height (low r)) := by
  obtain ⟨s,p,q,e⟩ := classify h.even h.transpose.even ne
  have hw : height (low r) = height s.grid := by
    rw [← height_perm (low r) p q]
    exact congrArg height (funext fun i => funext (e i))
  have f : height s.grid = 8 ∨ height s.grid = 16 ∨ height s.grid = 17 ∨
      height s.grid = 25 ∨ height s.grid = 33 := by cases s <;> decide
  rw [hw] at hm ⊢
  unfold stages
  split_ifs <;> omega

/-- Within a single scale, each successful move consumes one of the five stages.
A zero leading matrix permits immediate exact division. -/
theorem clear_level (e : ι ↪ S) (hu : U ∈ unitaryGroup ι ℂ)
    (h : HasExp (k+1) U) (hk : 1 ≤ k) :
    ∃ w v : List (Elem ι), w.length + v.length ≤ 4 * stages (level e (k+1) U) ∧
      HasExp k (product w * U * product v) := by
  suffices aux : ∀ n, stages (level e (k+1) U) ≤ n →
      ∃ w v : List (Elem ι), w.length + v.length ≤ 4*n ∧
        HasExp k (product w * U * product v) from aux _ le_rfl
  intro n
  induction n using Nat.strong_induction_on generalizing U with
  | h n ih =>
    intro hn
    by_cases he : ∀ i j, (pad e (digits (k+1) U) i j).a = 0
    · have h0 := lower_all h (fun i j => by simpa only [pad_at] using he (e i) (e j))
      exact ⟨[],[],by simpa⟩
    obtain ⟨a,b,hab,he',hl⟩ := step e hu h (by omega) he
    have hu' := (unitaryGroup ι ℂ).mul_mem ((unitaryGroup ι ℂ).mul_mem
      (product_unitary a) hu) (product_unitary b)
    have drop := stage_drop (conditions_of_unitary e hu h (by omega)) he hl
    have hn' := drop.trans_le hn
    obtain ⟨w,v,hwv,hg⟩ := ih _ hn' hu' he' le_rfl
    refine ⟨w++a,b++v,?_,?_⟩
    · rw [List.length_append,List.length_append]; omega
    · rw [product_append,product_append]
      simpa only [Matrix.mul_assoc] using hg

end QatlibQuantumCircuits.ExactCT14.Four
