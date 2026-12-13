module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

/-! # Depolarization on the single-photon diagonal

arXiv:1612.02303v1, protected transfer, diagonal of the depolarizing model.
-/

@[expose] public section

namespace QatlibQuantumCircuits.StateTransfer16

/-- The vacuum, horizontal, and vertical populations in the modeled channel. -/
noncomputable def diagonal (p vacuum horizontal vertical : ℝ) : ℝ × ℝ × ℝ :=
  (vacuum, (horizontal + vertical) * p / 2 + (1 - p) * horizontal,
    (horizontal + vertical) * p / 2 + (1 - p) * vertical)

/-- The vacuum term is unchanged and total single-photon population
is conserved by symmetrically redistributing the depolarized mass. -/
theorem population_preserved (p v h k : ℝ) :
    (diagonal p v h k).1 = v ∧
      (diagonal p v h k).2.1 + (diagonal p v h k).2.2 = h + k := by
  constructor
  · rfl
  · unfold diagonal
    dsimp
    ring

/-- The horizontal–vertical population contrast is attenuated by the
survival factor of the input polarization. -/
theorem contrast_attenuation (p v h k : ℝ) :
    (diagonal p v h k).2.1 - (diagonal p v h k).2.2 = (1 - p) * (h - k) := by
  unfold diagonal
  dsimp
  ring

end QatlibQuantumCircuits.StateTransfer16
