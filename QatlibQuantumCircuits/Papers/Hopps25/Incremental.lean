module

public import QatlibQuantumCircuits.Papers.Hopps25.Queries

/-!
# Two bounded searches with an explicit zero endpoint

The first test is independent at each horizon. Secondary tests at a
fixed horizon are monotone in the allowed cost.
-/

@[expose] public section

namespace QatlibQuantumCircuits.Hopps25.Search

def rise (p : ℕ → Bool) : ℕ → Option ℕ
  | 0 => if p 0 then some 0 else none
  | n+1 =>
    match rise p n with
    | some k => some k
    | none => if p (n+1) then some (n+1) else none

def descend (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => if p n then descend p n else n+1

def Least (p : ℕ → Bool) (k : ℕ) := p k = true ∧ ∀ j, p j = true → k ≤ j

theorem rise_none (p : ℕ → Bool) (n : ℕ) : rise p n = none ↔ ∀ i ≤ n, p i ≠ true := by
  induction n with
  | zero => simp [rise]
  | succ n ih =>
    rw [rise]
    cases he : rise p n with
    | some k =>
      have hn : ¬ ∀ i ≤ n+1, p i ≠ true :=
        fun h => by have := ih.mpr (fun i hi => h i (by omega)); simp [he] at this
      exact iff_of_false (by simp) hn
    | none =>
      have h := ih.mp he
      simp only [ne_eq,ite_eq_right_iff,reduceCtorEq,imp_false]
      constructor
      · intro h' i hi
        rcases hi.eq_or_lt with rfl|hi
        · exact h'
        · exact h i (Nat.le_of_lt_succ hi)
      · exact fun h' => h' _ le_rfl

theorem rise_some {p : ℕ → Bool} {n k : ℕ} (h : rise p n = some k) :
    k ≤ n ∧ Least p k := by
  induction n with
  | zero =>
    simp [rise] at h
    obtain ⟨hp,rfl⟩ := h
    exact ⟨le_rfl,hp,fun _ _ => Nat.zero_le _⟩
  | succ n ih =>
    rw [rise] at h
    cases he : rise p n with
    | some j =>
      rw [he] at h
      obtain rfl := Option.some.inj h
      exact ⟨(ih he).1.trans (Nat.le_succ _),(ih he).2⟩
    | none =>
      simp [he] at h
      obtain ⟨hp,rfl⟩ := h
      exact ⟨le_rfl,hp,fun i hi =>
        Nat.lt_of_not_ge (fun hin => (rise_none ..).mp he i hin hi)⟩

theorem rise_complete {p : ℕ → Bool} {n i : ℕ} (hi : i ≤ n) (hp : p i = true) :
    ∃ k, rise p n = some k ∧ k ≤ n ∧ Least p k := by
  cases he : rise p n with
  | none => exact False.elim ((rise_none ..).mp he i hi hp)
  | some k => exact ⟨k,rfl,rise_some he⟩

theorem descend_least {p : ℕ → Bool} (hm : ∀ i j, i ≤ j → p i = true → p j = true)
    {n : ℕ} (h : p n = true) : Least p (descend p n) := by
  induction n with
  | zero => exact ⟨h,fun _ _ => Nat.zero_le _⟩
  | succ n ih =>
    rw [descend]
    split
    · exact ih ‹_›
    · rename_i hn
      exact ⟨h,fun j hj => Nat.lt_of_not_ge (fun hle => hn (hm j n hle hj))⟩

/-- A pre-existing unsatisfiable horizon cannot be repaired by conjunction. -/
theorem stale {α : Type*} (P Q : α → Prop) (h : ¬ ∃ x, P x) : ¬ ∃ x, P x ∧ Q x :=
  fun ⟨x,hx,_⟩ => h ⟨x,hx⟩

/-- Return-on-failure alone has no return branch when the zero test succeeds. -/
theorem no_failure {p : ℕ → Bool} (hm : ∀ i j, i ≤ j → p i = true → p j = true)
    (h : p 0 = true) (n : ℕ) :
    ¬ (∃ i ≤ n, p i = false) ∧ descend p n = 0 := by
  constructor
  · rintro ⟨i,_,hi⟩
    exact Bool.false_ne_true (hi.symm.trans (hm 0 i (Nat.zero_le i) h))
  · exact Nat.eq_zero_of_le_zero ((descend_least hm (hm 0 n (Nat.zero_le _) h)).2 0 h)

end QatlibQuantumCircuits.Hopps25.Search
