module

public import Mathlib.Data.Sym.Card

/-! # Dimension of a fixed-photon Fock sector

Arienzo and collaborators, arXiv:2408.11111v2, §II A.
-/

@[expose] public section

namespace QatlibQuantumCircuits.PassiveBoson24

/-- Occupation configurations are multisets of mode labels, with size
equal to the number of particles. -/
abbrev Occupations (m n : ℕ) := Sym (Fin m) n

/-- Counting the occupation basis gives the fixed-number Fock dimension. -/
theorem occupation_count (m n : ℕ) :
    Fintype.card (Occupations m n) = (n + m - 1).choose n := by
  rw [Sym.card_sym_eq_choose, Fintype.card_fin, Nat.add_comm]

/-- Increasing the modes at positive particle count gives Pascal's
recurrence for the fixed-number basis size. -/
theorem occupation_pascal (m n : ℕ) :
    Fintype.card (Occupations (m + 2) (n + 1)) =
      Fintype.card (Occupations (m + 1) (n + 1)) +
        Fintype.card (Occupations (m + 2) n) := by
  simp only [occupation_count]
  rw [show n + 1 + (m + 2) - 1 = (n + m + 1) + 1 by omega,
    show n + 1 + (m + 1) - 1 = n + m + 1 by omega,
    show n + (m + 2) - 1 = n + m + 1 by omega, Nat.choose_succ_succ', Nat.add_comm]

end QatlibQuantumCircuits.PassiveBoson24
