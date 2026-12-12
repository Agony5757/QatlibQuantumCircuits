module

public import Mathlib.Data.ZMod.Basic

/-! # The Positive Davio gate identity

Yang, Al-Bayaty and Perkowski, arXiv:2506.20098v2, §2.1.1,
Eq. (3) and Figure 1.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DavioLayout25

/-- The binary action of a controlled-controlled-NOT on its target. -/
def toggle (controlA controlB target : ZMod 2) : ZMod 2 :=
  target + controlA * controlB

/-- Using the XOR of cofactors as a control makes the target the selected
cofactor, which is the single Toffoli realization of Positive Davio expansion. -/
theorem davio_cofactor (a f₀ f₁ : ZMod 2) :
    toggle a (f₀ + f₁) f₀ = (if a = 0 then f₀ else f₁) := by
  decide +revert

/-- Implementing the same Davio target computation twice restores the input target. -/
theorem toggle_twice (a b t : ZMod 2) :
    toggle a b (toggle a b t) = t := by
  decide +revert

end QatlibQuantumCircuits.DavioLayout25
