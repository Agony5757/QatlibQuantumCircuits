module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Group

/-! # The length-fourteen higher commutator

The improved Solovay–Kitaev result arXiv:2306.13158v2, §4.2, Eq. (4.7),
uses a cancellation within the word for a nested commutator.
-/

@[expose] public section

namespace QatlibQuantumCircuits.CubicSk23

/-- The source's commutator convention. -/
def bracket {G : Type*} [Group G] (x y : G) : G :=
  x * y * x⁻¹ * y⁻¹

/-- The displayed gate word after canceling one adjacent inverse pair. -/
def higherCommutatorWord {G : Type*} [Group G] (f g h : G) : List G :=
  [f, g, f⁻¹, h, g⁻¹, h⁻¹, g, f, g⁻¹, f⁻¹, h, g, h⁻¹, g⁻¹]

/-- The shorter word has the same group product as the higher commutator. -/
theorem higherCommutatorWord_prod {G : Type*} [Group G] (f g h : G) :
    (higherCommutatorWord f g h).prod = bracket (bracket f g) (bracket g h) := by
  simp only [higherCommutatorWord, bracket, List.prod_cons, List.prod_nil]
  group

/-- The displayed word uses fourteen letters. -/
theorem higherCommutatorWord_length {G : Type*} [Group G] (f g h : G) :
    (higherCommutatorWord f g h).length = 14 := rfl

end QatlibQuantumCircuits.CubicSk23
