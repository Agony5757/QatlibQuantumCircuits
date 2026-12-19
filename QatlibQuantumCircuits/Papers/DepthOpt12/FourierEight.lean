module

public import QatlibQuantumCircuits.Papers.DepthOpt12.WordDeterminant

/-!
# Exact determinant of the three-bit Fourier transform up to sign

The square of the normalized eight-point Fourier matrix reverses residues
modulo eight. That permutation is a product of three transpositions. The
root sums are checked in the same exact coefficient ring as the diagrams.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DepthOpt12.Fourier

open Matrix Hardware ExactCT14 Check Qatlib.Foundations.PureStateMath

noncomputable def eight : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun i j => ζ^(i.val*j.val)/rTwo^3

def reversal : Equiv.Perm (Fin 8) :=
  Equiv.swap 1 7 * Equiv.swap 2 6 * Equiv.swap 3 5

def turn : ℕ → Q
  | 0 => one
  | n+1 => timesT (turn n)

theorem eval_turn (k : ℕ) : (turn k).val = ζ^k := by
  induction k with
  | zero => simp [turn]
  | succ k ih => rw [turn,timesT_val,ih,pow_succ']

def partialSum (i j : ℕ) : ℕ → Q
  | 0 => zero
  | k+1 => plus (partialSum i j k) (turn (i*k+k*j))

theorem eval_sum (i j n : ℕ) :
    (partialSum i j n).val = ∑ k ∈ Finset.range n, ζ^(i*k+k*j) := by
  induction n with
  | zero => simp [partialSum]
  | succ k ih => rw [partialSum,plus_val,ih,eval_turn,Finset.sum_range_succ]

theorem sums : ∀ i j : Fin 8, same (partialSum i.val j.val 8)
    (if i = reversal j then scale 6 one else zero) := by decide +kernel

theorem square : eight * eight = permMatrix reversal := by
  ext i j
  rw [mul_apply]
  have h : ∀ k : Fin 8, eight i k * eight k j =
      ζ^(i.val*k.val+k.val*j.val)/rTwo^6 := by
    intro k
    rw [eight,of_apply,of_apply,div_mul_div_comm,← pow_add,← pow_add]
  simp only [h,← Finset.sum_div]
  rw [Fin.sum_univ_eq_sum_range (fun k => ζ^(i.val*k+k*j.val)) 8,
    ← eval_sum,same_eq (sums i j),permMatrix,of_apply]
  split
  · rw [scale_val,one_val,mul_one,div_self (pow_ne_zero _ rTwo_ne)]
  · simp

theorem det_squared : eight.det^2 = -1 := by
  rw [pow_two,← det_mul,square,perm_det,reversal,Equiv.Perm.sign_mul,Equiv.Perm.sign_mul,
    Equiv.Perm.sign_swap (by decide),Equiv.Perm.sign_swap (by decide),
    Equiv.Perm.sign_swap (by decide)]
  norm_num

end QatlibQuantumCircuits.DepthOpt12.Fourier
