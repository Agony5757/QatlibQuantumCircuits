module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring

/-! # CSS generator commutation and binary orthogonality

Huang, Li, Yeh, Kissinger, Mosca and Vasmer, arXiv:2307.02437v2, Definition 2.2.
-/

@[expose] public section

namespace QatlibQuantumCircuits.GraphicalCss23

open scoped Matrix

/-- The sign of an even or odd binary parity. -/
def paritySign (b : ZMod 2) : ℂ := if b = 0 then 1 else -1

private theorem paritySign_add (a b : ZMod 2) : paritySign (a + b) = paritySign a * paritySign b := by
  have bits : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  have twice : (1 : ZMod 2) + 1 = 0 := by decide
  rcases bits a with rfl | rfl <;> rcases bits b with rfl | rfl <;>
    simp [paritySign, twice]

/-- The X operator of a binary support shifts the computational label by that support. -/
def xAction {V : Type*} (support : V → ZMod 2)
    (f : (V → ZMod 2) → ℂ) (label : V → ZMod 2) : ℂ :=
  f (label + support)

/-- The Z operator of a binary support puts the corresponding parity sign on the label. -/
def zAction {V : Type*} [Fintype V] (support : V → ZMod 2)
    (f : (V → ZMod 2) → ℂ) (label : V → ZMod 2) : ℂ :=
  paritySign (support ⬝ᵥ label) * f label

/-- Exchanging the order of the two generator actions produces the parity sign of
their support overlap. -/
theorem xz_commutation_phase {V : Type*} [Fintype V] (a b : V → ZMod 2)
    (f : (V → ZMod 2) → ℂ) (label : V → ZMod 2) :
    xAction a (zAction b f) label = paritySign (b ⬝ᵥ a) * zAction b (xAction a f) label := by
  simp only [xAction, zAction, dotProduct_add, paritySign_add]
  ring

/-- A pair of X and Z generators commute on every state exactly when the two supports are
orthogonal over the binary field. -/
theorem xz_commute_iff {V : Type*} [Fintype V] (a b : V → ZMod 2) :
    (∀ f, xAction a (zAction b f) = zAction b (xAction a f)) ↔ b ⬝ᵥ a = 0 := by
  constructor
  · intro h
    have value := congrFun (h (fun _ => 1)) 0
    by_contra hn
    norm_num [xAction, zAction, paritySign, hn] at value
  · intro h f
    funext label
    rw [xz_commutation_phase a b f label]
    simp [h, paritySign]

/-- The CSS matrix condition says exactly that all cross-type generator pairs commute. -/
theorem css_orthogonality_iff {V I J : Type*} [Fintype V]
    (G : Matrix I V (ZMod 2)) (H : Matrix J V (ZMod 2)) :
    G * Hᵀ = 0 ↔ ∀ i j f, xAction (G i) (zAction (H j) f) = zAction (H j) (xAction (G i) f) := by
  constructor
  · intro eq i j
    have entry := congrArg (fun A : Matrix I J (ZMod 2) => A i j) eq
    apply (xz_commute_iff (G i) (H j)).mpr
    simpa [Matrix.mul_apply, dotProduct, mul_comm] using entry
  · intro eq
    ext i j
    have zero := (xz_commute_iff (G i) (H j)).mp (eq i j)
    simpa [Matrix.mul_apply, dotProduct, mul_comm] using zero

end QatlibQuantumCircuits.GraphicalCss23
