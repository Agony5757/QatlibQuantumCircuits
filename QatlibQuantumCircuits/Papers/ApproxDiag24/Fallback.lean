module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.Cube
public import QatlibQuantumCircuits.Papers.ApproxDiag24.PathStages

/-!
# Local distance score and the missing maximum update
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ApproxDiag24

open Finset

variable {α : Type*} [Fintype α]

def restSet [DecidableEq α] (p : List α) (x : α) := univ.filter fun y => y ∉ p ∧ y ≠ x

def score [DecidableEq α] (n : ℕ) (d : α → α → ℕ) (w : α → ℝ) (ω : ℝ) (p : List α) (x : α) :=
  if x ∈ p then 0 else w x + ω * ∑ y ∈ restSet p x, ((n:ℝ) - d x y) * w y

section
variable [DecidableEq α] {n : ℕ} {d e : α → α → ℕ} {a b : α → ℝ} {p : List α} {x : α}

theorem visited (n : ℕ) (d : α → α → ℕ) (w : α → ℝ) (ω : ℝ) (h : x ∈ p) :
    score n d w ω p x = 0 := by simp [score,h]

theorem own_score (n : ℕ) (d : α → α → ℕ) (ω : ℝ) (hx : x ∉ p) (ht : a x < b x)
    (he : ∀ y ∈ restSet p x, a y = b y) : score n d a ω p x < score n d b ω p x := by
  simp only [score,ite_eq_right hx]
  have hm := sum_congr (rfl : restSet p x = _) fun y hy =>
    congrArg (((n:ℝ) - d x y) * ·) (he y hy)
  rw [hm]
  exact add_lt_add_left ht _

theorem closer (n : ℕ) (hx : x ∉ p) {ω : ℝ} (hw : 0 ≤ ω)
    (ha : ∀ y ∈ restSet p x, 0 ≤ a y) (hd : ∀ y ∈ restSet p x, d x y ≤ e x y) :
    score n e a ω p x ≤ score n d a ω p x := by
  simp only [score,ite_eq_right hx]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ hw
  exact sum_le_sum fun y hy => mul_le_mul_of_nonneg_right
    (sub_le_sub_left (by exact_mod_cast hd y hy) _) (ha y hy)

end

theorem proximity {V : Type*} [Fintype V] (x y : Mask V) :
    0 ≤ (Fintype.card V : ℝ) - distance x y := by
  rw [sub_nonneg]
  exact_mod_cast (card_le_univ (ones (x+y)))

/-- Even if the candidate score is reset, failing to update maxScore
can select the last positive candidate instead of a maximizer. -/
def stale (w : α → ℝ) (p : List α) :=
  p.foldl (fun incumbent i => if 0 < w i then some i else incumbent) none

omit [Fintype α] in
theorem stale_choice {w : α → ℝ} {i j : α} (h : 0 < w j) (he : w j < w i) :
    stale w [i,j] = some j ∧ ¬ Path.Best w (fun x => x ∈ [i,j]) j := by
  exact ⟨by simp [stale,h],fun hm => he.not_ge (hm.2 i List.mem_cons_self)⟩

/-- The formula sums all unused vertices, including those below threshold. -/
theorem inactive_contribution :
    score 2 (fun _ _ : Bool => 1) (fun _ => 1/4) 1 [] false = 1/2 ∧
    (1/4:ℝ) < 1/2 := by
  have he : restSet [] false = {true} := by decide +kernel
  norm_num [score,he]

end QatlibQuantumCircuits.ApproxDiag24
