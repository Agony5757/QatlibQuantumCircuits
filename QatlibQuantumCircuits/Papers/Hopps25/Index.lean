module

public import QatlibQuantumCircuits.Papers.Hopps25.Level

/-!
# Index bounds in Eq. (16)
-/

@[expose] public section

namespace QatlibQuantumCircuits.Hopps25.Level

variable {K : ℕ}

/-- A later position i=k+offset, offset positive. The forbidden level m
satisfies m=l-j for 0 ≤ j < l. -/
def Printed (D : Map K) :=
  ∀ k l, D k l = true → ∀ i, k < i → ∀ (m : Fin K) (j : ℕ),
    j < l.val → m.val + j = l.val → D i m ≠ true

theorem printed_iff (f : Fin K → Fin K) :
    Printed (oneHot f) ↔ ∀ k i, k < i → (f i).val = 0 ∨ f k < f i := by
  simp only [Printed,oneHot,Ne,decide_eq_true_eq]
  constructor
  · intro h k i hi
    by_contra! hb
    exact h k _ rfl i hi (f i) ((f k).val - (f i).val) (by omega) (by omega) rfl
  · rintro h k _ rfl i hi _ j hj hm rfl
    have := h k i hi
    omega

def Corrected (D : Map K) :=
  ∀ k l, D k l = true → ∀ i, k < i → ∀ (m : Fin K) (j : ℕ),
    0 < j → j ≤ l.val → m.val + j = l.val → D i m ≠ true

theorem corrected_iff (D : Map K) : Corrected D ↔ Ordered D := by
  constructor
  · intro h k l hk i hi m hm
    by_contra! hb
    exact h k l hk i hi m (l.val - m.val) (by omega) (by omega) (by omega) hm
  · intro h k l hk i hi m j hj _ he hm
    have := h k l hk i hi m hm
    omega

def down (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0
def repeatedLevel (i : Fin 3) : Fin 3 := if i = 0 then 0 else 1

theorem descending : Unique (oneHot down) ∧ Next (oneHot down) ∧ Printed (oneHot down) ∧
    ¬ Ordered (oneHot down) := by
  refine ⟨(unique_iff _).mpr ⟨down,rfl,?_⟩,?_,(printed_iff down).mpr ?_,?_⟩
  · intro f hf
    funext i
    have h := congrFun (congrFun hf i) (down i)
    simpa [oneHot] using h.symm
  · unfold Next
    decide +kernel
  · decide +kernel
  · exact fun h => (show ¬down 0 ≤ down 1 by decide) ((ordered_iff _).mp h (by decide : (0 : Fin 2) ≤ 1))

theorem repeated : Ordered (oneHot repeatedLevel) ∧ Next (oneHot repeatedLevel) ∧ ¬ Printed (oneHot repeatedLevel) := by
  have h : Monotone repeatedLevel := by unfold Monotone; decide +kernel
  refine ⟨(ordered_iff _).mpr h,monotone_next h,fun hp => ?_⟩
  exact (show ¬ ((repeatedLevel 2).val = 0 ∨ repeatedLevel 1 < repeatedLevel 2) by decide)
    ((printed_iff _).mp hp 1 2 (by decide))

end QatlibQuantumCircuits.Hopps25.Level
