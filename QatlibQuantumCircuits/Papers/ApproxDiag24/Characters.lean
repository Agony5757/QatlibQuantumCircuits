module

public import QatlibQuantumCircuits.Concepts.BinaryCircuit.Cnot
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-!
# Real Walsh characters of the binary register
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ApproxDiag24

open Matrix

abbrev Mask (V : Type*) := V → ZMod 2

def paritySign (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

theorem binary (b : ZMod 2) : b = 0 ∨ b = 1 := by revert b; decide

theorem sign_sum (a b : ZMod 2) : paritySign (a+b) = paritySign a * paritySign b := by
  rcases binary a with rfl|rfl <;> rcases binary b with rfl|rfl <;>
    simp [paritySign,show (1+1 : ZMod 2) = 0 by decide]

variable {V : Type*} [Fintype V]

def chi (s x : Mask V) : ℝ := paritySign (s ⬝ᵥ x)

theorem chi_cases (s x : Mask V) : chi s x = 1 ∨ chi s x = -1 := by
  unfold chi paritySign
  split <;> simp

@[simp] theorem chi_zero (x : Mask V) : chi 0 x = 1 := by simp [chi,paritySign]

theorem chi_comm (s x : Mask V) : chi s x = chi x s := by rw [chi,chi,dotProduct_comm]

theorem chi_add (s x y : Mask V) : chi s (x+y) = chi s x * chi s y := by
  rw [chi,chi,chi,dotProduct_add,sign_sum]

theorem add_chi (s t x : Mask V) : chi (s+t) x = chi s x * chi t x := by
  rw [chi,chi,chi,add_dotProduct,sign_sum]

@[simp] theorem chi_sq (s x : Mask V) : chi s x ^ 2 = 1 := by
  rcases chi_cases s x with h|h <;> simp [h]

variable [DecidableEq V]

theorem mask_card : Fintype.card (Mask V) = 2 ^ Fintype.card V := by
  simp [Mask,ZMod.card]

theorem balanced {s : Mask V} (hs : s ≠ 0) : ∑ x, chi s x = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, s i ≠ 0 := Function.ne_iff.mp hs
  let t : Mask V := Pi.single i 1
  have ht : chi s t = -1 := by simp [chi,t,paritySign,hi]
  have he := Equiv.sum_comp (Equiv.addRight t) (chi s)
  simp only [Equiv.coe_addRight,chi_add,ht,mul_neg_one,Finset.sum_neg_distrib] at he
  linarith

theorem orthogonal (s t : Mask V) :
    ∑ x, chi s x * chi t x = if s = t then (Fintype.card (Mask V) : ℝ) else 0 := by
  split
  · rename_i h
    subst t
    simp [← sq]
  · rename_i h
    simp only [← add_chi]
    apply balanced
    intro he
    apply h
    funext i
    have e : s i + t i = 0 := congrFun he i
    exact (show ∀ a b : ZMod 2, a+b = 0 → a = b by decide) _ _ e

end QatlibQuantumCircuits.ApproxDiag24
