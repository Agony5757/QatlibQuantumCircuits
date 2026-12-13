module

public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Basic

/-! The three neighboring moduli in the residue number addition construction. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

@[expose] public section

namespace QatlibQuantumCircuits.RnsAdder24

private theorem coprime_succ (n : ℕ) : n.Coprime (n + 1) :=
  Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)

/-- All three pairwise coprimality predicates hold for every positive bit width. -/
theorem neighbor_moduli_coprime (n : ℕ) (hn : 0 < n) :
    Nat.Coprime (2 ^ n - 1) (2 ^ n) ∧ Nat.Coprime (2 ^ n) (2 ^ n + 1) ∧
      Nat.Coprime (2 ^ n - 1) (2 ^ n + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hpos := Nat.two_pow_pos (k + 1)
  have hfirst : 2 ^ (k + 1) - 1 + 1 = 2 ^ (k + 1) := by omega
  refine ⟨?_, coprime_succ _, ?_⟩
  · simpa only [hfirst] using coprime_succ (2 ^ (k + 1) - 1)
  · have htwo : Nat.Coprime (2 ^ (k + 1) - 1) 2 := by
      apply Nat.Coprime.symm
      rw [Nat.prime_two.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero, Nat.pow_succ]
      omega
    rw [show (2 ^ (k + 1) + 1 : ℕ) = (2 ^ (k + 1) - 1) + 2 by omega]
    exact Nat.coprime_self_add_right.mpr htwo

/-- Reducing both words before adding gives the same exact final residue in each modulus. -/
theorem channel_add (a b modulus : ℕ) :
    (a % modulus + b % modulus) % modulus = (a + b) % modulus :=
  (Nat.add_mod a b modulus).symm

end QatlibQuantumCircuits.RnsAdder24
