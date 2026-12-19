module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.Moments

/-!
# Two four-row omissions on three wires

The first three rows are the coordinate characters. The last row is
the sum of either two or three coordinates. Only the second choice
has the fourth-order correlation term.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ApproxDiag24.FourRows

open Moments Real

abbrev Q := Fin 3
abbrev R := Mask Q
def x : R := ![1,0,0]
def y : R := ![0,1,0]
def z : R := ![0,0,1]
def p : R := ![1,1,0]
def q : R := ![1,1,1]

def triple (u : ℝ) := add (add (add (0 : Angles Q) x u) y u) z u

theorem constant (u : ℝ) : C (triple u) 0 = cos u ^ 3 := by
  simp only [triple,c_add,s_add,c_zero,s_zero,zero_add]
  simp +decide
  ring

theorem pair_zero (u : ℝ) : S (triple u) p = 0 := by
  simp only [triple,s_add,c_add,s_zero,c_zero]
  simp +decide

theorem triple_coefficient (u : ℝ) : S (triple u) q = -(sin u ^ 3) := by
  simp only [triple,s_add,c_add,s_zero,c_zero]
  simp +decide
  ring

theorem odd_dependence (u v : ℝ) : C (add (triple u) p v) 0 = cos u ^ 3 * cos v := by
  rw [c_add,zero_add,constant,pair_zero,zero_mul,sub_zero]

theorem even_dependence (u v : ℝ) : C (add (triple u) q v) 0 =
    cos u ^ 3 * cos v + sin u ^ 3 * sin v := by
  rw [c_add,zero_add,constant,triple_coefficient,neg_mul,sub_neg_eq_add]

end QatlibQuantumCircuits.ApproxDiag24.FourRows
