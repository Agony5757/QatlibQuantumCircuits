module

public import QatlibQuantumCircuits.Papers.ExactCT14.DigitGram
import Mathlib.Tactic.FinCases

/-!
# A strict measure inside one denominator level

Most legal moves strictly reduce the binary weight. The diagonal pattern can
keep the same weight while opening two zero columns. One extra bit distinguishes
that transition. Both parts of the measure are invariant under permutations
and transposition.
-/

@[expose] public section

namespace QatlibQuantumCircuits.ExactCT14.Four

/-- Number of odd entries in the cleared matrix. -/
def weight (A : Grid) := ∑ i, ∑ j, (A i j).val

/-- At least one empty line in either direction. -/
abbrev Blank (A : Grid) := (∃ i, ∀ j, A i j = 0) ∨ (∃ j, ∀ i, A i j = 0)

/-- The tie breaker is relevant only at weight eight. -/
def height (A : Grid) : ℕ := 2 * weight A + if Blank A then 0 else 1

theorem weight_perm (A : Grid) (p q : Equiv.Perm S) :
    weight (fun i j => A (p i) (q j)) = weight A := by
  unfold weight
  exact Fintype.sum_equiv p _ _ fun i => Fintype.sum_equiv q _ _ (fun j => rfl)

theorem height_perm (A : Grid) (p q : Equiv.Perm S) :
    height (fun i j => A (p i) (q j)) = height A := by
  have iff : Blank (fun i j => A (p i) (q j)) ↔ Blank A := by
    constructor
    · rintro (⟨i,hi⟩|⟨j,hj⟩)
      · exact .inl ⟨p i,fun a => by obtain ⟨l,rfl⟩ := q.surjective a; exact hi l⟩
      · exact .inr ⟨q j,fun a => by obtain ⟨l,rfl⟩ := p.surjective a; exact hj l⟩
    · rintro (⟨i,hi⟩|⟨j,hj⟩)
      · obtain ⟨l,rfl⟩ := p.surjective i
        exact .inl ⟨l,fun a => hi (q a)⟩
      · obtain ⟨l,rfl⟩ := q.surjective j
        exact .inr ⟨l,fun a => hj (p a)⟩
  unfold height
  simp only [weight_perm, iff]

theorem height_transpose (A : Grid) : height (Function.swap A) = height A := by
  have hw : weight (Function.swap A) = weight A := Finset.sum_comm
  have hb : Blank (Function.swap A) ↔ Blank A := or_comm
  unfold height
  simp only [hw,hb]

theorem height_bound (A : Grid) : height A ≤ 33 := by
  have h : weight A ≤ ∑ _i : S, ∑ _j : S, (1:ℕ) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    exact Nat.le_of_lt_succ (ZMod.val_lt (A i j))
  have hw : weight A ≤ 16 := by simpa [S] using h
  unfold height
  split <;> omega

/-- The new support at unchanged scale. -/
def after (r : Residues) (i j : S) (b c : F) : Grid :=
  fun u l => if u=i ∨ u=j then output r i j b c l else (r u l).a

/-- One admissible row move, recording activity so no padded position is used. -/
def CanMove (r : Residues) : Prop :=
  ∃ (i j : S) (b c : F), i ≠ j ∧ (∃ l, (r i l).a = 1) ∧ Ready r i j b ∧
    height (after r i j b c) < height (low r)

variable {r : Residues}

/-- Pull a choice of two indices back through arbitrary row and column permutations. -/
theorem unpermute (p q : Equiv.Perm S)
    (h : CanMove (fun i j => r (p i) (q j))) : CanMove r := by
  obtain ⟨i,j,b,c,hij,⟨l,hl⟩,hr,hd⟩ := h
  refine ⟨p i,p j,b,c,p.injective.ne hij,⟨q l,hl⟩,?_,?_⟩
  · intro z
    obtain ⟨t,rfl⟩ := q.surjective z
    exact hr t
  · have e : after (fun i j => r (p i) (q j)) i j b c =
        fun u l => after r (p i) (p j) b c (p u) (q l) := by
      funext u l
      simp [after, output]
    rw [e,height_perm] at hd
    exact lt_of_lt_of_eq hd (height_perm (low r) p q)

/-- Clearing one active entry without creating new ones forces strict progress. -/
theorem strict_move (i j : S) (b c : F) (hne : i ≠ j) (hr : Ready r i j b)
    (noNew : ∀ l, (r i l).a = 0 → output r i j b c l = 0)
    (loss : ∃ l, (r i l).a = 1 ∧ output r i j b c l = 0) : CanMove r := by
  obtain ⟨l,hl,he⟩ := loss
  refine ⟨i,j,b,c,hne,⟨l,hl⟩,hr,?_⟩
  have hle (u v : S) : (after r i j b c u v).val ≤ (low r u v).val := by
    unfold after low
    split
    next h =>
      have e : (r u v).a = (r i v).a := by
        rcases h with rfl | rfl
        · rfl
        · exact (hr v).1.symm
      rw [e]
      rcases cases_bit (r i v).a with h0|h1
      · rw [noNew v h0,h0]
      · rw [h1]
        exact Nat.le_of_lt_succ (ZMod.val_lt _)
    next => exact le_rfl
  have hlt : weight (after r i j b c) < weight (low r) := by
    refine Finset.sum_lt_sum (fun u _ => Finset.sum_le_sum fun v _ => hle u v)
      ⟨i,Finset.mem_univ _,Finset.sum_lt_sum (fun v _ => hle i v) ⟨l,Finset.mem_univ _,?_⟩⟩
    simp [after,low,hl,he]
  unfold height
  split_ifs <;> omega

/-- A matched full pair always loses an entry by choosing its free third digit. -/
theorem full_move (i j : S) (b : F) (hne : i ≠ j) (hr : Ready r i j b)
    (full : ∀ l, (r i l).a = 1) : CanMove r := by
  let c := (r i 0).c + b * (r i 0).b + (r j 0).c
  apply strict_move i j b c hne hr
  · exact fun l h => (one_ne_zero ((full l).symm.trans h)).elim
  · refine ⟨0,full 0,?_⟩
    unfold output c
    rw [full]
    grind

end QatlibQuantumCircuits.ExactCT14.Four
