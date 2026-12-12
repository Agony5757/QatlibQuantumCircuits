module

public import Mathlib.Data.ZMod.Basic

/-! # Half-open interval entanglers

Welch, Bocharov and Svore, arXiv:1412.5608v4, §4.2, Eq. (18) and
Propositions 2–3.
-/

@[expose] public section

namespace QatlibQuantumCircuits.WelchDiag14

/-- Flip the target bit if the natural value of the control register lies in `[p,q)`.
The theorem works for every register width by specializing the control type to `Fin (2^n)`. -/
def entangle {m : ℕ} (p q : ℕ) (s : Fin m × ZMod 2) : Fin m × ZMod 2 :=
  (s.1, s.2 + if p ≤ s.1.val ∧ s.1.val < q then 1 else 0)

/-- An empty activation interval gives the identity on all basis labels. -/
theorem entangle_empty {m : ℕ} (p : ℕ) (s : Fin m × ZMod 2) :
    entangle p p s = s := by
  have empty : ¬ (p ≤ s.1.val ∧ s.1.val < p) := fun h => (Nat.not_lt_of_ge h.1) h.2
  simp [entangle, empty]

/-- Consecutive half-open activation intervals concatenate when their endpoints are ordered. -/
theorem entangle_adjacent {m : ℕ} {p q r : ℕ} (hpq : p ≤ q) (hqr : q ≤ r)
    (s : Fin m × ZMod 2) :
    entangle p q (entangle q r s) = entangle p r s := by
  rcases s with ⟨i, b⟩
  by_cases hq : i.val < q
  · have hqr' : i.val < r := Nat.lt_of_lt_of_le hq hqr
    simp [entangle, hq, hqr', Nat.not_le_of_lt hq]
  · have hqi : q ≤ i.val := Nat.le_of_not_gt hq
    simp [entangle, hq, hqi, Nat.le_trans hpq hqi]

end QatlibQuantumCircuits.WelchDiag14
