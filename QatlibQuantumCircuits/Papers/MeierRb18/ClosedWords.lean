module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-! # The closed ideal sequence with one faulty gate

Meier, arXiv:1811.10040v1, §2.1.4, Eqs. (2.18)–(2.19).
-/

@[expose] public section

namespace QatlibQuantumCircuits.MeierRb18

/-- The ideal action of a word listed in execution order. -/
def execute {G : Type*} [Group G] (word : List G) : G := word.reverse.prod

/-- The ideal inverting gate closes any ideal word. -/
theorem inverse_closes {G : Type*} [Group G] (word : List G) :
    (execute word)⁻¹ * execute word = 1 := by
  exact inv_mul_cancel _

/-- In a closed sequence with a single error after the selected gate, the effective
error is the conjugate by the ideal prefix through that gate. -/
theorem single_fault_conjugate {G : Type*} [Group G] (before after : List G) (err : G) :
    (execute after * execute before)⁻¹ * (execute after * err * execute before) =
      (execute before)⁻¹ * err * execute before := by
  simp [mul_inv_rev, mul_assoc]

/-- Expressing an error after the selected gate in its input frame conjugates it
by that gate. Removing the selected gate from the prefix uses this input-frame error. -/
theorem single_fault_input_frame {G : Type*} [Group G] (before after : List G)
    (selected err : G) :
    (execute after * selected * execute before)⁻¹ *
      (execute after * err * selected * execute before) =
        (execute before)⁻¹ * (selected⁻¹ * err * selected) * execute before := by
  simp [mul_inv_rev, mul_assoc]

/-- Dropping the selected gate from the prefix while keeping the original
after-gate error is valid exactly when the selected gate commutes with the error. -/
theorem after_error_same_frame_iff {G : Type*} [Group G] (before : List G)
    (selected err : G) :
    (execute before)⁻¹ * (selected⁻¹ * err * selected) * execute before =
      (execute before)⁻¹ * err * execute before ↔ err * selected = selected * err := by
  constructor
  · intro h
    have core := mul_left_cancel (mul_right_cancel h)
    have moved := congrArg (fun x => selected * x) core
    simpa only [← mul_assoc, mul_inv_cancel, one_mul] using moved
  · intro h
    rw [mul_assoc selected⁻¹, h, ← mul_assoc selected⁻¹, inv_mul_cancel, one_mul]

end QatlibQuantumCircuits.MeierRb18
