module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.Importance

/-!
# A separated grid of diagonal phase values

A failed approximation at one entry need not force a large normalized
diagonal error. The counting argument will therefore retain a set of
exceptional entries with controlled cardinality.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ApproxDiag24.Grid

open Real

def point {q : ℕ} (i : Fin q) := (i.val : ℝ) / q

theorem separation {q : ℕ} {i j : Fin q} (h : i < j) :
    1 / (q:ℝ) ≤ point j - point i ∧ point j - point i ≤ 1 := by
  have hq : (0:ℝ) < q := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have he : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from h)
  have hj : (j.val : ℝ) < q := by exact_mod_cast j.isLt
  rw [point,point,← sub_div]
  constructor
  · exact div_le_div_of_nonneg_right (by linarith) hq.le
  · exact (div_le_one hq).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) i.val])

theorem gap {q : ℕ} {i j : Fin q} (h : i < j) :
    1 / (4*(q:ℝ)) ≤ ‖phase (point j) - phase (point i)‖ / 2 := by
  obtain ⟨h₁,h₂⟩ := separation h
  let v := point j - point i
  have hp : 0 ≤ v := (by positivity : (0:ℝ) ≤ 1 / (q:ℝ)).trans h₁
  have hπ : v ≤ π := h₂.trans (by linarith [two_le_pi])
  have hs := mul_le_sin (show 0 ≤ v/2 by positivity) (by linarith)
  have he : (1:ℝ)/2 ≤ 2/π := (le_div_iff₀ pi_pos).mpr (by linarith [pi_le_four])
  rw [chord]
  calc
    _ = (1 / (q:ℝ)) / 4 := by ring
    _ ≤ 1/2 * (v/2) := by linarith
    _ ≤ 2/π * (v/2) := mul_le_mul_of_nonneg_right he (by positivity)
    _ ≤ _ := hs.trans (le_abs_self _)

theorem one_value {q : ℕ} {ε : ℝ} {i j : Fin q} {w : ℂ}
    (hr : 4*ε < 1/(4*(q:ℝ))) (hi : ‖phase (point i) - w‖/2 ≤ 2*ε)
    (hj : ‖phase (point j) - w‖/2 ≤ 2*ε) : i = j := by
  have hb := norm_sub_le_norm_sub_add_norm_sub (phase (point i)) w (phase (point j))
  rw [norm_sub_rev w] at hb
  rcases lt_trichotomy i j with h|h|h
  · have hg := gap h
    rw [norm_sub_rev] at hg
    linarith
  · exact h
  · linarith [gap h]

end QatlibQuantumCircuits.ApproxDiag24.Grid
