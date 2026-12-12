module

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum

/-! # Uniqueness of the numerical stabilizer scalar parameters

Backens, arXiv:1602.08954v1, Proposition 5.1.3 and Theorem 5.1.5.
The normal form consists of an integer magnitude exponent and one of
eight phase indices.
-/

@[expose] public section

namespace QatlibQuantumCircuits.StabThesis16

/-- The phase generator for the eight representatives. -/
noncomputable def eighthRoot : ℂ := Complex.exp (2 * Real.pi * Complex.I / 8)

/-- The magnitude and phase of a stabilizer scalar in numerical normal form. -/
noncomputable def scalarForm (exponent : ℤ) (phase : Fin 8) : ℂ :=
  ((Real.sqrt 2 ^ exponent : ℝ) : ℂ) * eighthRoot ^ phase.val

/-- The norm recovers the positive magnitude term, independently of
the phase index. -/
theorem scalarForm_norm (exponent : ℤ) (phase : Fin 8) :
    ‖scalarForm exponent phase‖ = Real.sqrt 2 ^ exponent := by
  have normRoot : ‖eighthRoot‖ = 1 := by
    rw [eighthRoot, Complex.norm_exp]
    simp
  have nonnegative : 0 ≤ Real.sqrt 2 ^ exponent := by positivity
  rw [scalarForm, norm_mul, norm_pow, normRoot, one_pow, mul_one,
    Complex.norm_real, Real.norm_of_nonneg nonnegative]

/-- Equality of nonzero scalar normal forms forces both their integral
exponents and their chosen phase indices to coincide. -/
theorem scalarForm_injective : Function.Injective (fun p : ℤ × Fin 8 => scalarForm p.1 p.2) := by
  rintro ⟨r, s⟩ ⟨r', s'⟩ equal
  have greater : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have magnitudes := congrArg norm equal
  simp only [scalarForm_norm] at magnitudes
  have hr : r = r' := (zpow_right_strictMono₀ greater).injective magnitudes
  subst r'
  have nonzero : ((Real.sqrt 2 ^ r : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < Real.sqrt 2 ^ r).ne'
  have powers : eighthRoot ^ s.val = eighthRoot ^ s'.val :=
    mul_left_cancel₀ nonzero equal
  have root : IsPrimitiveRoot eighthRoot 8 := by
    simpa [eighthRoot] using Complex.isPrimitiveRoot_exp 8 (by decide)
  have hs : s = s' := Fin.ext (root.pow_inj s.isLt s'.isLt powers)
  exact Prod.ext rfl hs

end QatlibQuantumCircuits.StabThesis16
