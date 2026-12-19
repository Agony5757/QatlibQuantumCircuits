module

public import QatlibQuantumCircuits.Papers.Hopps25.Mask

/-!
# Gate-to-layer variables and contiguity
-/

@[expose] public section

namespace QatlibQuantumCircuits.Hopps25.Level

abbrev Map (K : ℕ) := Fin K → Fin K → Bool

variable {K : ℕ}

def Unique (D : Map K) :=
  ∀ k, (∃ l, D k l = true) ∧ ∀ l m, D k l = true → D k m = true → l = m

def oneHot (f : Fin K → Fin K) : Map K := fun k l => decide (f k = l)

theorem unique_iff (D : Map K) : Unique D ↔ ∃! f, D = oneHot f := by
  constructor
  · intro h
    choose f hf using fun k => (h k).1
    refine ⟨f,?_,fun g hg => ?_⟩
    · funext k l
      apply Bool.eq_iff_iff.mpr
      simp only [oneHot,decide_eq_true_eq]
      exact ⟨fun he => (h k).2 _ _ (hf k) he,fun e => e ▸ hf k⟩
    · funext k
      have e := hf k
      simpa [hg,oneHot] using e
  · rintro ⟨f,rfl,_⟩ k
    simp [oneHot]

/-- If a layer occurs again at any later cell, it occurs in the next cell. -/
def Next (D : Map K) :=
  ∀ k l, D k l = true → ∀ i, k < i → D i l = true →
    ∀ j : Fin K, j.val = k.val + 1 → D j l = true

def Interval (D : Map K) :=
  ∀ k l, D k l = true → ∀ i, k ≤ i → D i l = true →
    ∀ j, k ≤ j → j ≤ i → D j l = true

theorem interval_iff (D : Map K) : Next D ↔ Interval D := by
  constructor
  · intro h k l hk i hki hi j hkj hji
    cases K
    · exact Fin.elim0 k
    induction j using Fin.induction with
    | zero =>
      have he : k = 0 := le_antisymm hkj (Fin.zero_le _)
      rwa [← he]
    | succ j ih =>
      by_cases he : k = j.succ
      · rwa [← he]
      have ej : j.succ.val = j.castSucc.val + 1 := rfl
      exact h j.castSucc l (ih (by omega) (by omega)) i (by omega) hi j.succ rfl
  · intro h k l hk i hki hi j hj
    exact h k l hk i hki.le hi j (by omega) (by omega)

def Ordered (D : Map K) :=
  ∀ k l, D k l = true → ∀ i, k < i → ∀ m, D i m = true → l ≤ m

theorem ordered_iff (f : Fin K → Fin K) : Ordered (oneHot f) ↔ Monotone f := by
  simp only [Ordered,oneHot,decide_eq_true_eq]
  constructor
  · intro h i j hij
    rcases hij.eq_or_lt with rfl|hij
    · exact le_rfl
    · exact h i _ rfl j hij _ rfl
  · rintro h i _ rfl j hij _ rfl
    exact h hij.le

theorem monotone_next {f : Fin K → Fin K} (h : Monotone f) : Next (oneHot f) := by
  rw [interval_iff]
  simp only [Interval,oneHot,decide_eq_true_eq]
  rintro k l rfl i _ hi j hk hj
  exact le_antisymm ((h hj).trans_eq hi) (h hk)

def Bound (D : Map K) (d : ℕ) := ∀ k l, d ≤ l.val → D k l ≠ true

theorem bound_iff (f : Fin K → Fin K) (d : ℕ) :
    Bound (oneHot f) d ↔ ∀ k, (f k).val < d := by
  simp only [Bound,oneHot,Ne,decide_eq_true_eq]
  constructor
  · exact fun h k => Nat.lt_of_not_ge (fun he => h k (f k) he rfl)
  · rintro h k _ hl rfl
    exact (h k).not_ge hl

theorem occupied {f : Fin K → Fin K} {d : ℕ} (h : Bound (oneHot f) d) :
    (Finset.univ.image f).card ≤ d := by
  let s := Finset.univ.image f
  have hs : s.image Fin.val ⊆ Finset.range d := by
    intro j hj
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hl
    exact Finset.mem_range.mpr ((bound_iff _ _).mp h k)
  simpa [Finset.card_image_of_injective _ Fin.val_injective,s] using Finset.card_le_card hs

end QatlibQuantumCircuits.Hopps25.Level
