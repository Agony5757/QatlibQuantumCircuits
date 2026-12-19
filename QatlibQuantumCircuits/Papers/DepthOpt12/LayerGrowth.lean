module

public import QatlibQuantumCircuits.Papers.DepthOpt12.Matchings
import Mathlib.Tactic.Ring

/-!
# The layer count is not uniformly exponential in the wire count

The full six-gate instruction set contains the n! matching layers on 2n
wires. These eventually defeat any proposed bound c b^(2n), even with a
base b larger than the number of gate kinds. This does not affect the
runtime bound in terms of the actual layer alphabet.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DepthOpt12.Hardware

private theorem powers_le_tail (k r : ℕ) : k^r ≤ (k+r).factorial := by
  induction r with
  | zero => rw [pow_zero,add_zero]; exact Nat.factorial_pos k
  | succ r ih =>
    rw [← Nat.add_assoc,Nat.factorial_succ,pow_succ']
    exact Nat.mul_le_mul (by omega) ih

/-- Arbitrarily late violations for every natural multiplicative constant.
Ceiling any proposed real constant only strengthens the violated inequality. -/
theorem exceed_exponential (b C threshold : ℕ) (hb : 0 < b) :
    ∃ n ≥ threshold, C * b^(2*n) < (device (Ports n)).catalogue.length := by
  let k := (C+1)*b^4+threshold+1
  have hk : 1 ≤ k := by unfold k; omega
  have h0 : (C+1)*b^4 ≤ k := by unfold k; omega
  have hp : C < (C+1)^k := by
    have e := Nat.pow_le_pow_right (show 0 < C+1 by omega) hk
    rw [pow_one] at e; omega
  refine ⟨k+k,by unfold k;omega,?_⟩
  calc
    C * b^(2*(k+k)) = C * (b^4)^k := by rw [← pow_mul, show 2*(k+k)=4*k by omega]
    _ < (C+1)^k * (b^4)^k := Nat.mul_lt_mul_of_pos_right hp (by positivity)
    _ ≤ k^k := by rw [← mul_pow]; exact Nat.pow_le_pow_left h0 _
    _ ≤ (k+k).factorial := powers_le_tail _ _
    _ ≤ _ := factorial_layers (by omega)

/-- In particular the alphabet of §2 has six primitive kinds. -/
theorem six_gate_counterexample :
    ¬ ∃ C threshold : ℕ, ∀ n ≥ threshold,
      (device (Ports n)).catalogue.length ≤ C * 6^(2*n) := by
  rintro ⟨C,N,h⟩
  obtain ⟨n,hn,e⟩ := exceed_exponential 6 C N (by decide)
  exact (not_le_of_gt e) (h n hn)

end QatlibQuantumCircuits.DepthOpt12.Hardware
