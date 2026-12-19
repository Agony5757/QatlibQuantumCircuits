module

public import QatlibQuantumCircuits.Papers.CnotHoles23.RoutedProgram
import Mathlib.Tactic.Linarith

/-!
# What the reported overhead data determine

Table 1, EPTCS 384 p. 86. Columns are 5, 15, 25 and 50 percent non-CNOT
gates relative to the input CNOT count. Rows are the two grids, Aspen,
QX5 and Tokyo. Each entry below is a pair of reported percentages in
hundredths of a percentage point. These checks do not infer a limit from
finitely many experiments.
-/

@[expose] public section

namespace QatlibQuantumCircuits.CnotHoles23.Benchmark

open Matrix

def counts : Fin 5 → Fin 4 → ℤ × ℤ :=
  ![![(-4310,8079),(3412,20870),(9193,25590),(18210,30680)],
    ![(1311,34450),(15440,51110),(26390,56460),(43700,60690)],
    ![(4731,55540),(23120,89310),(37960,102700),(61490,111900)],
    ![(3227,46190),(19720,69880),(32240,78360),(52780,83770)],
    ![(3317,39310),(18360,48100),(28930,50020),(44070,49820)]]

def gap (i : Fin 5) (j : Fin 4) : ℤ := (counts i j).2 - (counts i j).1

/-- The smallest displayed gap, in hundredths of a percentage point. -/
theorem table_comparison :
    (∀ i j, (counts i j).1 < (counts i j).2 ∧ 5750 ≤ gap i j) ∧ gap 4 3 = 5750 := by
  decide +kernel

/-- The absolute percentage-point advantage need not decrease at each
successive proportion. -/
theorem grid_difference : gap 0 0 = 12389 ∧ gap 0 1 = 17458 ∧ gap 0 0 < gap 0 1 := by
  decide +kernel

/-- Signed overhead in hundredths of a percentage point. The baseline is
the original CNOT count only. -/
def overhead (input result : ℕ) : ℚ := 10000 * ((result : ℚ) - input) / input

theorem overhead_lt {m a b : ℕ} (hm : 0 < m) :
    overhead m a < overhead m b ↔ a < b := by
  have h : (0:ℚ) < m := by exact_mod_cast hm
  rw [overhead,overhead,div_lt_div_iff_of_pos_right h,
    mul_lt_mul_iff_right₀ (by norm_num : (0:ℚ)<10000),sub_lt_sub_iff_right]
  exact_mod_cast Iff.rfl

theorem rounding_stable (i : Fin 5) (j : Fin 4) {a b : ℚ}
    (ha : a ≤ ((counts i j).1 : ℚ) + 50) (hb : ((counts i j).2 : ℚ) - 50 ≤ b) : a < b := by
  have hg : (5750:ℚ) ≤ (counts i j).2 - (counts i j).1 := by
    exact_mod_cast (table_comparison.1 i j).2
  linarith

/-- At any finite cutoff, every nonnegative multiple of the baseline is
compatible with the same preceding sequence of measurements. -/
theorem arbitrary_tail (cap k : ℕ) (sample : ℕ → ℕ) :
    ∃ f : ℕ → ℕ, (∀ n ≤ cap, f n = sample n) ∧
      ∀ n > cap, overhead n (f n) = 10000 * ((k:ℚ) - 1) := by
  refine ⟨fun n => if n ≤ cap then sample n else k*n,fun n hn => ite_eq_left hn,?_⟩
  intro n hn
  change overhead n (if n ≤ cap then sample n else k*n) = _
  rw [ite_eq_right (not_le_of_gt hn),overhead,
    div_eq_iff (show (n:ℚ) ≠ 0 by exact_mod_cast (show n ≠ 0 by omega))]
  push_cast
  ring

/-- The same finite observations can be extended with either strict
ordering. A universal asymptotic ranking needs more assumptions. -/
theorem opposite_tails (cap : ℕ) (comb slice : ℕ → ℕ) :
    ∃ f g u v : ℕ → ℕ,
      (∀ n ≤ cap, f n = comb n ∧ g n = slice n ∧ u n = comb n ∧ v n = slice n) ∧
      ∀ n > cap, overhead n (f n) < overhead n (g n) ∧ overhead n (v n) < overhead n (u n) := by
  obtain ⟨f,hf,ef⟩ := arbitrary_tail cap 1 comb
  obtain ⟨g,hg,eg⟩ := arbitrary_tail cap 2 slice
  obtain ⟨u,hu,eu⟩ := arbitrary_tail cap 2 comb
  obtain ⟨v,hv,ev⟩ := arbitrary_tail cap 1 slice
  exact ⟨f,g,u,v,fun n hn => ⟨hf n hn,hg n hn,hu n hn,hv n hn⟩,fun n hn => by
    rw [ef n hn,eg n hn,ev n hn,eu n hn]; norm_num⟩

end QatlibQuantumCircuits.CnotHoles23.Benchmark
