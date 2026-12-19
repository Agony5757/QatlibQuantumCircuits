module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Order.Field.Rat

/-!
# Evaluating the displayed count and depth columns

One unit is one tenth of a percentage point. The intervals below certify
truncation to one decimal place. Every available row has the same weight.
Negative savings remain in the mean.
-/

@[expose] public section

namespace QatlibQuantumCircuits.Hopps25.Benchmark

abbrev Reading := ℕ × ℕ

def saving (r : Reading) : ℚ := 1000 * ((r.1 : ℚ) - r.2) / r.1

def average (xs : List Reading) : ℚ := (xs.map saving).sum / xs.length

def Summary (xs : List Reading) (peak mean : ℕ) : Prop :=
  (∀ r ∈ xs, 0 < r.1 ∧ saving r < (peak : ℚ) + 1) ∧
  (∃ r ∈ xs, (peak : ℚ) ≤ saving r) ∧
  (mean : ℚ) ≤ average xs ∧ average xs < (mean : ℚ) + 1

instance (xs : List Reading) (peak mean : ℕ) : Decidable (Summary xs peak mean) := by
  unfold Summary
  infer_instance

theorem identifies {xs : List Reading} {p m p' m' : ℕ} (h : Summary xs p m)
    (h' : Summary xs p' m') : p = p' ∧ m = m' := by
  obtain ⟨r,hr,hp⟩ := h.2.1
  obtain ⟨r',hr',hp'⟩ := h'.2.1
  have h1 : (p : ℚ) < p' + 1 := hp.trans_lt (h'.1 r hr).2
  have h2 : (p' : ℚ) < p + 1 := hp'.trans_lt (h.1 r' hr').2
  have h3 : (m : ℚ) < m' + 1 := h.2.2.1.trans_lt h'.2.2.2
  have h4 : (m' : ℚ) < m + 1 := h'.2.2.1.trans_lt h.2.2.2
  exact ⟨Nat.le_antisymm (Nat.le_of_lt_succ (by exact_mod_cast h1))
      (Nat.le_of_lt_succ (by exact_mod_cast h2)),
    Nat.le_antisymm (Nat.le_of_lt_succ (by exact_mod_cast h3))
      (Nat.le_of_lt_succ (by exact_mod_cast h4))⟩

end QatlibQuantumCircuits.Hopps25.Benchmark
