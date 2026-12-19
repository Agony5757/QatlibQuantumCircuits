module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.Interaction
public import QatlibQuantumCircuits.Papers.ApproxDiag24.Largest

/-!
# The two competing subsets of four gadgets

All eight coefficients are nonzero. The retained constant term is
identical in both choices and every magnitude is at most 2u.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ApproxDiag24.FourRows

open Real Moments

def axes : Finset R := {x,y,z}
def greedy : Finset R := (insert p axes)ᶜ
def better : Finset R := (insert q axes)ᶜ

def data (u : ℝ) (s : R) : ℝ :=
  if s ∈ axes then u else if s = p then tilt u else 2*u

theorem sizes : greedy.card = 4 ∧ better.card = 4 ∧ (0 : R) ∈ greedy ∧ (0 : R) ∈ better := by
  decide +kernel

variable {u : ℝ}

theorem magnitude (h : 0 < u) (hu : u ≤ 1/20) (s : R) :
    0 < data u s ∧ data u s ≤ 2*u := by
  have ht := tilt_bounds h hu
  unfold data
  split_ifs <;> constructor <;> linarith

theorem selected_larger (h : 0 < u) (hu : u ≤ 1/20) :
    ∀ s ∈ greedy, ∀ t ∉ greedy, |data u t| < |data u s| := by
  intro s hs t ht
  have ha := (magnitude h hu t).1
  have hb := (magnitude h hu s).1
  rw [abs_of_pos ha,abs_of_pos hb]
  simp only [greedy,Finset.mem_compl,Finset.mem_insert,not_or] at hs ht
  rw [data,data,ite_eq_right hs.2,ite_eq_right hs.1]
  have hm := tilt_bounds h hu
  split_ifs with he he
  · linarith
  · exact hm.2
  · tauto

theorem top (h : 0 < u) (hu : u ≤ 1/20) : Largest (data u) greedy :=
  fun i hi j hj => (selected_larger h hu i hi j hj).le

theorem precise_rank (h : 0 < u) (hu : u ≤ 1/20) :
    ∀ i ∈ greedy, ∀ j ∉ greedy, importance (data u j) < importance (data u i) := by
  intro i hi j hj
  have hx := magnitude h hu i
  apply principal_strict (selected_larger h hu i hi j hj)
  rw [abs_of_pos hx.1]
  linarith [Real.two_le_pi]

theorem axes_sum (u : ℝ) (t : R) :
    ∑ s ∈ axes, data u s * chi s t = triple u t := by
  simp +decide [axes,data,triple,Moments.add]
  ring

theorem greedy_phase (u : ℝ) :
    series (restrict (data u) greedyᶜ) = add (triple u) p (tilt u) := by
  funext t
  rw [selected,greedy,compl_compl,Finset.sum_insert (by decide : p ∉ axes),axes_sum]
  rw [show data u p = tilt u by simp +decide [data]]
  exact add_comm _ _

theorem better_phase (u : ℝ) :
    series (restrict (data u) betterᶜ) = add (triple u) q (2*u) := by
  funext t
  rw [selected,better,compl_compl,Finset.sum_insert (by decide : q ∉ axes),axes_sum]
  rw [show data u q = 2*u by simp +decide [data]]
  exact add_comm _ _

theorem strict_improvement (h : 0 < u) (hu : u ≤ 1/20) :
    loss (data u) better < loss (data u) greedy := by
  have he : loss (data u) better ^ 2 < loss (data u) greedy ^ 2 := by
    rw [correlation,correlation,better_phase,greedy_phase,even_dependence,odd_dependence]
    linarith [reversal h hu]
  by_contra! hn
  exact he.not_ge (pow_le_pow_left₀ (error_nonneg _ _) hn _)

end QatlibQuantumCircuits.ApproxDiag24.FourRows
