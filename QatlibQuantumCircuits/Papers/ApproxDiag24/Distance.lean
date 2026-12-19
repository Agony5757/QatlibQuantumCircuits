module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.PhaseOmission
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.Linarith

/-!
# Three readings of the displayed error

The complex square in Eq. (2), the half-Euclidean norm of the diagonal
difference, and the root mean square of the half-chords are kept separate.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ApproxDiag24

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
def UnitEntries (a : ι → ℂ) : Prop := ∀ i, ‖a i‖ = 1

def printedSq (a b : ι → ℂ) := ∑ i, ((a i - b i) / 2)^2

def euclidean (a b : ι → ℂ) : ℝ := Real.sqrt (diagonalErrorSq a b)

def meanSq (a b : ι → ℂ) : ℝ := diagonalErrorSq a b / Fintype.card ι

def error (a b : ι → ℂ) : ℝ := Real.sqrt (meanSq a b)

theorem error_nonneg (a b : ι → ℂ) : 0 ≤ error a b := Real.sqrt_nonneg _

theorem sum_nonneg (a b : ι → ℂ) : 0 ≤ diagonalErrorSq a b :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem sq_error (a b : ι → ℂ) : error a b ^ 2 = meanSq a b :=
  Real.sq_sqrt (div_nonneg (sum_nonneg a b) (Nat.cast_nonneg _))

theorem normalized (a b : ι → ℂ) :
    error a b = euclidean a b / Real.sqrt (Fintype.card ι) := by
  rw [error,meanSq,Real.sqrt_div (sum_nonneg ..),euclidean]

theorem euclidean_sq (a b : ι → ℂ) : euclidean a b ^ 2 = diagonalErrorSq a b :=
  Real.sq_sqrt (sum_nonneg _ _)

theorem error_comm (a b : ι → ℂ) : error a b = error b a := by
  simp only [error,meanSq,diagonalErrorSq,norm_sub_rev (a _) (b _)]

theorem error_le_one {a b : ι → ℂ} (ha : UnitEntries a) (hb : UnitEntries b) :
    error a b ≤ 1 := by
  have hs : diagonalErrorSq a b ≤ Fintype.card ι := by
    calc
      _ ≤ ∑ _ : ι, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        have h := norm_sub_le (a i) (b i)
        rw [ha,hb] at h
        have hn := norm_nonneg (a i - b i)
        nlinarith
      _ = _ := by simp
  have hm : meanSq a b ≤ 1 := by
    by_cases h : (Fintype.card ι : ℝ) = 0
    · simp [meanSq,h]
    · rw [meanSq,div_le_iff₀ (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h)),one_mul]
      exact hs
  exact (Real.sqrt_le_one).mpr hm

theorem error_eq_zero (a b : ι → ℂ) : error a b = 0 ↔ a = b := by
  constructor
  · intro he
    have hs := sq_error a b
    rw [he,zero_pow (by decide : 2 ≠ 0),meanSq] at hs
    rcases div_eq_zero_iff.mp hs.symm with hz|hz
    · funext i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
        sq_nonneg (‖a i - b i‖ / 2))).mp hz i (Finset.mem_univ i)
      simpa [sub_eq_zero] using hi
    · have hc : Fintype.card ι = 0 := by exact_mod_cast hz
      have := Fintype.card_eq_zero_iff.mp hc
      exact Subsingleton.elim _ _
  · rintro rfl
    simp [error,meanSq,diagonalErrorSq]

end QatlibQuantumCircuits.ApproxDiag24
