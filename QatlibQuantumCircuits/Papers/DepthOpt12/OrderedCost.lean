module

public import QatlibQuantumCircuits.Papers.DepthOpt12.OrderedSearch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# End-to-end work of the ordered collision search

For a fixed register the RAM model charges constant work for an ordered key
comparison and group operation. The bound counts generation, building the
product keys, merge sorting, the linear collision pass, concatenation and
the depth scan. It does not charge for constructing the instruction library.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DepthOpt12.Ordered

/-- Largest exponent of a table at depth d. -/
def half (d : ℕ) := (d+1)/2

/-- Uniform table bound. -/
def size (b d : ℕ) := b ^ half d

/-- Sum of the individual table size bounds, including the identity test. -/
def volume (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | d+1 => volume b d + size b (d+1)

theorem size_mono {b d e : ℕ} (hb : 2 ≤ b) (hle : d ≤ e) : size b d ≤ size b e :=
  Nat.pow_le_pow_right (by omega) (by unfold half; omega)

theorem size_pos {b : ℕ} (hb : 2 ≤ b) (d : ℕ) : 1 ≤ size b d :=
  Nat.one_le_pow _ _ (by omega)

theorem half_log {b : ℕ} (hb : 2 ≤ b) (d : ℕ) : half d ≤ Nat.log 2 (size b d) := by
  calc
    _ = Nat.log 2 (2 ^ half d) := (Nat.log_pow (by decide : 1 < 2) _).symm
    _ ≤ _ := Nat.log_mono_right (Nat.pow_le_pow_left hb _)

/-- A valid replacement for the geometric step in §3. The two consecutive
tests share a half-depth, so a factor of four covers all depths. -/
theorem volume_bound {b : ℕ} (hb : 2 ≤ b) (cap : ℕ) : volume b cap ≤ 4 * size b cap := by
  induction cap using Nat.twoStepInduction with
  | zero => simp [volume,size,half]
  | one =>
    change 1+b^1 ≤ 4*b^1
    rw [pow_one]; omega
  | more n ih _ =>
    have h : 2 * size b n ≤ size b (n+1+1) := by
      unfold size
      rw [show half (n+1+1) = half n+1 by unfold half; omega,pow_succ']
      exact Nat.mul_le_mul_right _ hb
    have h' := size_mono hb (show n+1 ≤ n+2 by omega)
    rw [volume,volume]
    change volume b n + size b (n+1) + size b (n+1+1) ≤ 4*size b (n+1+1)
    change size b (n+1) ≤ size b (n+1+1) at h'
    omega

theorem generate_bound (b d : ℕ) : generate b d ≤ (3*d+1) * b^d := by
  induction d with
  | zero => simp [generate]
  | succ d ih =>
    rw [generate]
    calc
      _ ≤ b * ((3*d+1) * b^d) + 3 * b^(d+1) := Nat.add_le_add_right (Nat.mul_le_mul_left _ ih) _
      _ = _ := by ring

theorem build_bound {b d m : ℕ} (hb : 2 ≤ b) (hm : m ≤ half d) :
    buildWork b m ≤ (4 * Nat.log 2 (size b d) + 4) * size b d := by
  unfold buildWork
  have h := hm.trans (half_log hb d)
  calc
    _ ≤ (3*m+1)*b^m + (m+3)*b^m := Nat.add_le_add_right (generate_bound _ _) _
    _ = (4*m+4) * b^m := by ring
    _ ≤ _ := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) hm)

variable {G : Type*} [Group G] [LinearOrder G] {L : List G}

/-- Work per depth, including the following branch of the outer scan. -/
theorem probe_bound (hb : 2 ≤ L.length) (U : G) (d : ℕ) :
    (probe L U d).2 + 1 ≤ (20*Nat.log 2 (size L.length d)+28) * size L.length d := by
  have ha : d/2 ≤ half d := by unfold half; omega
  have hz : d-d/2 ≤ half d := by unfold half; omega
  have hx : (left L U d).length ≤ size L.length d :=
    (sizes L U d).1.le.trans (Nat.pow_le_pow_right (by omega) ha)
  have hy : (right L d).length ≤ size L.length d :=
    (sizes L U d).2.le.trans (Nat.pow_le_pow_right (by omega) hz)
  have hc := collide_cost hx hy
  have hp := build_bound hb ha
  have hq := build_bound hb hz
  let N := size L.length d
  let q := Nat.log 2 N
  have ht : d ≤ 2*q := by have hh : half d ≤ q := half_log hb d; unfold half at hh; omega
  have hm : 2*q+4 ≤ (2*q+4)*N := Nat.le_mul_of_pos_right _ (size_pos hb d)
  change (collide _ _).2 + _ + _ + d + 1 + 1 ≤ (20*q+28)*N
  change (collide _ _).2 ≤ (10*q+16)*N + 2 at hc
  change _ ≤ (4*q+4)*N at hp hq
  rw [show (20*q+28)*N = (10*q+16)*N + (4*q+4)*N + (4*q+4)*N + (2*q+4)*N by ring]
  omega

theorem scan_volume (hb : 2 ≤ L.length) (U : G) (cap : ℕ) :
    (scan L U cap).2 ≤ (20*Nat.log 2 (size L.length cap)+28) * volume L.length cap := by
  induction cap with
  | zero =>
    have h := probe_bound hb U 0
    rw [show size L.length 0 = 1 by simp [size,half]] at h ⊢
    rw [volume,scan]
    omega
  | succ n ih =>
    have hp := probe_bound hb U (n+1)
    have hm := Nat.log_mono_right (b:=2) (size_mono hb (show n ≤ n+1 by omega))
    have hi := ih.trans (Nat.mul_le_mul_right (volume L.length n)
      (show 20*Nat.log 2 (size L.length n)+28 ≤ 20*Nat.log 2 (size L.length (n+1))+28 by omega))
    rw [volume,Nat.mul_add,scan]
    cases h : (scan L U n).1 <;> dsimp only <;> omega

/-- Explicit O(N log N) bound where N = b^⌈L/2⌉, without a false geometric
inequality or a unit-cost Cartesian search. -/
theorem scan_cost (hb : 2 ≤ L.length) (U : G) (cap : ℕ) (hc : 1 ≤ cap) :
    (scan L U cap).2 ≤ 192 * size L.length cap * Nat.log 2 (size L.length cap) := by
  have hq : 1 ≤ Nat.log 2 (size L.length cap) := by
    apply le_trans _ (half_log hb cap)
    unfold half; omega
  calc
    _ ≤ (20*Nat.log 2 (size L.length cap)+28) * volume L.length cap := scan_volume hb U cap
    _ ≤ (48*Nat.log 2 (size L.length cap)) * (4*size L.length cap) :=
      Nat.mul_le_mul (by omega) (volume_bound hb cap)
    _ = _ := by ring

end QatlibQuantumCircuits.DepthOpt12.Ordered
