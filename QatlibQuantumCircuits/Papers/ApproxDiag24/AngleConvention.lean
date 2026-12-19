module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.Chord
public import QatlibQuantumCircuits.Papers.Hopps25.Uniform

/-!
# Parity phases, sign phases and symmetric rotations

A Walsh coefficient u gives the pair (exp(iu), exp(−iu)). In a symmetric
Z gate the angle in radians is −2u. The relative parity phase uses that
same angle and an additional scalar exp(iu).
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ApproxDiag24

open Real Hopps25

def turns (u : ℝ) := -u / π

theorem radians (u : ℝ) : 2*π*turns u = -2*u := by
  unfold turns
  field_simp

theorem cis_phase (t : ℝ) : cis t = phase (2*π*t) := by
  rw [cis,phase,mul_comm (Complex.I)]

theorem sign_rule (u : ℝ) (b : ZMod 2) :
    2*π*(-(turns u/2) + phaseBit (turns u) b) = u * paritySign b := by
  have h := radians u
  rcases binary b with rfl|rfl <;> simp [phaseBit,paritySign] <;> linarith

theorem gate_angle (u : ℝ) (b : ZMod 2) :
    rz (turns u) b b = phase (u * paritySign b) := by
  rw [rz,rotate,Matrix.diagonal_apply_eq,cis_phase,sign_rule]

def relative (v : ℝ) (b : ZMod 2) := phase (phaseBit v b)

theorem relative_angle (u : ℝ) (b : ZMod 2) :
    phase (u * paritySign b) = phase u * relative (-2*u) b := by
  rw [relative,← phase_add]
  congr 1
  rcases binary b with rfl|rfl <;> simp [phaseBit,paritySign]
  ring

theorem phase_pi : phase π = -1 := by rw [phase,mul_comm,Complex.exp_pi_mul_I]

/-- A scalar does not repair the printed half-coefficient parity gate. -/
theorem wrong_half : ¬ ∃ c : ℂ, ∀ b : ZMod 2,
    phase (π * paritySign b) = c * relative (π/2) b := by
  rintro ⟨c,h⟩
  have h0 := h 0
  have h1 := h 1
  have hp : phase (-π) = -1 := by
    have ht := phase_add π (-π)
    rw [add_neg_cancel,phase_zero,phase_pi,neg_one_mul] at ht
    simpa using congrArg Neg.neg ht.symm
  simp [relative,phaseBit,paritySign,phase_pi,hp] at h0 h1
  have hh : phase (π/2) * phase (π/2) = -1 := by
    rw [← phase_add,add_halves,phase_pi]
  rw [← h0,neg_one_mul] at h1
  have he : phase (π/2) = 1 := (neg_inj.mp h1).symm
  rw [he] at hh
  norm_num at hh

end QatlibQuantumCircuits.ApproxDiag24
