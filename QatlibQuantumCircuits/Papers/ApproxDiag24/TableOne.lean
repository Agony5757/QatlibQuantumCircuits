module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.Decimal

/-!
# Certified residuals for every reported one-gadget error
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ApproxDiag24.FiveWire

def halfAngle (i : I) : ℚ := mag i / 20000
def observed (i : I) : ℚ := reported i / 10000

set_option maxHeartbeats 800000 in
theorem rational_check : ∀ i : I, |poly (halfAngle i) - observed i| ≤ 57/1000000 :=
  by decide +kernel

theorem rounded_gap : 53/1000000 < |poly (halfAngle 12) - observed 12| := by decide +kernel

theorem interval (e : I ≃ R) (i : I) :
    |importance (angles e (e i)) - (poly (halfAngle i):ℝ)| ≤ 1/1000000 := by
  have hb : (mag i : ℝ) ≤ 27625 := by exact_mod_cast (extremes i).2.1
  have hn := Nat.cast_nonneg (α:=ℝ) (mag i)
  have ha : (halfAngle i:ℝ) = |angles e (e i)|/2 := by
    rw [magnitudes,halfAngle]
    push_cast
    ring
  rw [principal (by rw [magnitudes]; linarith [Real.pi_gt_three]),← ha]
  exact approximate _ (by rw [ha,magnitudes,abs_of_nonneg (by positivity)]; linarith)

theorem all_single (e : I ≃ R) (i : I) :
    |importance (angles e (e i)) - (observed i:ℝ)| < 6/100000 := by
  have hp : |(poly (halfAngle i):ℝ) - (observed i:ℝ)| ≤ 57/1000000 := by
    have hc := (Rat.cast_le (K := ℝ)).mpr (rational_check i)
    push_cast at hc
    exact hc
  have ht := abs_sub_le (importance (angles e (e i))) (poly (halfAngle i):ℝ) (observed i:ℝ)
  linarith [interval e i]

theorem beyond_half_unit (e : I ≃ R) :
    1/20000 < |importance (angles e (e 12)) - (observed 12:ℝ)| := by
  have hp : 53/1000000 < |(poly (halfAngle 12):ℝ) - (observed 12:ℝ)| := by
    have hc := (Rat.cast_lt (K := ℝ)).mpr rounded_gap
    push_cast at hc
    exact hc
  have ht := abs_sub_le (poly (halfAngle 12):ℝ) (importance (angles e (e 12))) (observed 12:ℝ)
  rw [abs_sub_comm (poly (halfAngle 12):ℝ) (importance _)] at ht
  linarith [interval e 12]

end QatlibQuantumCircuits.ApproxDiag24.FiveWire
