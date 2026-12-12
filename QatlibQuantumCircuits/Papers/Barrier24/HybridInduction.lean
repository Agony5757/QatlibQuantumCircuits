module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # Safety from a hybrid discrete-time barrier certificate

Lewis, Soudjani and Zuliani, arXiv:2408.07591v1, Theorem 4.2 and inequalities (4a)–(4e).
-/

@[expose] public section

namespace QatlibQuantumCircuits.Barrier24

/-- With nonincrease at block boundaries, the one-step drift bounds the excursion inside
each block. -/
theorem bounded_barrier_excursion (values : ℕ → ℝ) (k : ℕ) (hk : 0 < k)
    (drift : ℝ) (hd : 0 ≤ drift) (initial : values 0 ≤ 0)
    (oneStep : ∀ t, values (t + 1) ≤ values t + drift)
    (blockStep : ∀ q, values (k * (q + 1)) ≤ values (k * q)) :
    ∀ t, values t ≤ k * drift := by
  have blocks (q : ℕ) : values (k * q) ≤ 0 := by
    induction q with
    | zero => simpa using initial
    | succ q ih => exact (blockStep q).trans ih
  have tails (start length : ℕ) : values (start + length) ≤ values start + length * drift := by
    induction length with
    | zero => simp
    | succ length ih =>
      calc
        values (start + (length + 1)) ≤ values (start + length) + drift := by
          simpa only [Nat.add_assoc] using oneStep (start + length)
        _ ≤ values start + (length + 1 : ℕ) * drift := by
          push_cast
          linarith
  intro t
  have q := blocks (t / k)
  have r := tails (k * (t / k)) (t % k)
  have ends : k * (t / k) + t % k = t := by
    simpa [Nat.add_comm] using Nat.mod_add_div t k
  rw [ends] at r
  have hr : (t % k : ℕ) ≤ k := (Nat.mod_lt t hk).le
  have cast : ((t % k : ℕ) : ℝ) ≤ k := by exact_mod_cast hr
  linarith [mul_le_mul_of_nonneg_right cast hd]

/-- A k-step hybrid certificate excludes unsafe states on any trace from an initial state. -/
theorem hybrid_barrier_safe {State : Type*} (step : ℕ → State → State)
    (trace : ℕ → State) (htrace : ∀ t, trace (t + 1) = step t (trace t))
    (isUnsafe : State → Prop) (barrier : ℕ → State → ℝ) (k : ℕ) (hk : 0 < k)
    (ε γ d : ℝ) (hε : 0 ≤ ε) (hγ : 0 ≤ γ) (threshold : k * (ε + γ) < d)
    (initial : barrier 0 (trace 0) ≤ 0)
    (separation : ∀ t z, isUnsafe z → d ≤ barrier t z)
    (stateDrift : ∀ t z, barrier t (step t z) - barrier t z ≤ ε)
    (timeDrift : ∀ t z, barrier (t + 1) z - barrier t z ≤ γ)
    (blockStep : ∀ q, barrier (k * (q + 1)) (trace (k * (q + 1))) ≤ barrier (k * q) (trace (k * q))) :
    ∀ t, ¬ isUnsafe (trace t) := by
  have oneStep t : barrier (t + 1) (trace (t + 1)) ≤ barrier t (trace t) + (ε + γ) := by
    rw [htrace t]
    linarith [stateDrift t (trace t), timeDrift t (step t (trace t))]
  have upper := bounded_barrier_excursion (fun t => barrier t (trace t)) k hk (ε + γ)
    (add_nonneg hε hγ) initial oneStep blockStep
  intro t bad
  exact (not_le_of_gt (lt_of_le_of_lt (upper t) threshold)) (separation t (trace t) bad)

end QatlibQuantumCircuits.Barrier24
