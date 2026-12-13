module

public import Mathlib.Logic.Equiv.Basic

/-! Basis action of the ququint flag in the five-qubit controlled phase. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

@[expose] public section

namespace QatlibQuantumCircuits.QquintToff23

/-- The two logical bits occupy the first four levels, with the first bit most significant. -/
def encode (a b : Bool) : Fin 5 :=
  ⟨2 * a.toNat + b.toNat, by cases a <;> cases b <;> decide⟩

/-- Controlled exchange of levels three and four in the target ququint. -/
def flag (control target : Fin 5) : Fin 5 :=
  if control = 3 then Equiv.swap 3 4 target else target

/-- For all four input bits the flag reaches level four exactly for the all-one basis label. -/
theorem flag_eq_aux_iff (a b c d : Bool) :
    flag (encode a b) (encode c d) = 4 ↔ (a && b && c && d) = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- The controlled exchange is involutive on every control and target label. -/
theorem flag_uncompute (control target : Fin 5) : flag control (flag control target) = target := by
  by_cases h : control = 3
  · simp [flag, h]
  · simp [flag, h]

/-- With the last logical bit in levels zero and one, the central CZ flips exactly the all-one label. -/
theorem five_bit_phase_label (a b c d e : Bool) :
    (flag (encode a b) (encode c d) = 4 ∧ e = true) ↔ (a && b && c && d && e) = true := by
  rw [flag_eq_aux_iff]
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

end QatlibQuantumCircuits.QquintToff23
