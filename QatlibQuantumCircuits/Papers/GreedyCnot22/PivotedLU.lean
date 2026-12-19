module

public import QatlibQuantumCircuits.Papers.GreedyCnot22.LUFactors
public import QatlibQuantumCircuits.Papers.GreedyCnot22.FastRun

/-!
# The two-sided LU strategy with a tunable pivot score

Goubault de Brugière et al., arXiv:2201.06508v1, §4.2. Maintain
P₁ A P₂ = L B, where B stores the completed upper rows and the active
remainder. Swapping active rows also permutes the earlier multipliers.
The chosen row is read in its new column order before elimination.
-/

@[expose] public section

namespace QatlibQuantumCircuits.GreedyCnot22

open BinaryCircuit Finset

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) (ZMod 2)
local notation "Perm" => Equiv.Perm (Fin n)

/-- A score on potential pivots. Smaller scores are preferred among the
nonzero entries in the unprocessed square. -/
abbrev PivotScore (n : ℕ) :=
  Matrix (Fin n) (Fin n) (ZMod 2) → Fin n → Fin n × Fin n → ℕ

/-- Nonzero pivots in the unprocessed square at stage q. -/
def pivots (B : Mat) (q : Fin n) : Finset (Fin n × Fin n) :=
  univ.filter fun x => q ≤ x.1 ∧ q ≤ x.2 ∧ B x.1 x.2 = 1

/-- Move the selected pivot to the diagonal before reading its row. -/
def pivotBlock (B : Mat) (q r c : Fin n) : Mat :=
  perm (Equiv.swap q r) * B * perm (Equiv.swap q c)

/-- Trace of the pivot decisions, including the two permutations.
At stage k only k columns of L and k rows of the upper matrix are final. -/
inductive LUTrace (score : PivotScore n) (A : Mat) : ℕ → Perm → Perm → Mat → Mat → Prop
  | start : LUTrace score A 0 (Equiv.refl _) (Equiv.refl _) 1 A
  | step {q r c : Fin n} {σ τ : Perm} {L B : Mat}
      (previous : LUTrace score A q.val σ τ L B)
      (valid : (r, c) ∈ pivots B q)
      (best : ∀ x ∈ pivots B q, score B q (r, c) ≤ score B q x) :
      LUTrace score A (q.val + 1) ((Equiv.swap q r).trans σ) (τ.trans (Equiv.swap q c))
        (perm (Equiv.swap q r) * L * perm (Equiv.swap q r).symm *
          pivotFactor (pivotBlock B q r c) q)
        (pivotFactor (pivotBlock B q r c) q * pivotBlock B q r c)

variable {A L B : Matrix (Fin n) (Fin n) (ZMod 2)}
  {σ τ : Equiv.Perm (Fin n)} {k : ℕ} {score : PivotScore n}

/-- Every pivot step preserves the exact two-sided factorization, the
finished columns and invertibility of the evolving upper matrix. -/
theorem LUTrace.correct (tr : LUTrace score A k σ τ L B) (inv : IsUnit A) :
    perm σ * A * perm τ = L * B ∧ PartialLower L k ∧ Through B k ∧ IsUnit B := by
  induction tr with
  | start =>
    refine ⟨by simp [perm], ⟨⟨?_, ?_⟩, fun _ _ _ => rfl⟩, by simp [Through], inv⟩
    · exact fun i j lt => Matrix.one_apply_ne lt.ne
    · exact fun i => Matrix.one_apply_eq i
  | @step q r c σ τ L B _ valid _ ih =>
    obtain ⟨eq, lower, upper, unit⟩ := ih
    obtain ⟨qr, qc, bit⟩ := (mem_filter.mp valid).2
    let s := Equiv.swap q r
    let t := Equiv.swap q c
    let M := pivotBlock B q r c
    let R := pivotFactor M q
    have ss : perm s.symm * perm s = 1 := perm_cancel s.symm
    have rr : R * R = 1 := pivot_involution _ _
    have reversible : IsUnit R := ⟨⟨R, R, rr, rr⟩, rfl⟩
    have moved : Through M q.val ∧ M q q = 1 := swap_pivot upper qr qc bit
    refine ⟨?_, (lower.swap qr).mul (pivot_lower _ _), pivot_clears moved.1 moved.2,
      reversible.mul (((perm_unit s).mul unit).mul (perm_unit t))⟩
    change perm (s.trans σ) * A * perm (τ.trans t) =
      perm s * L * perm s.symm * R * (R * (perm s * B * perm t))
    calc
      _ = perm s * (perm σ * A * perm τ) * perm t := by
        rw [← perm_comp, ← perm_comp]
        simp only [mul_assoc]
      _ = _ := by
        rw [eq]
        simp only [mul_assoc]
        rw [← mul_assoc R R, rr, one_mul, ← mul_assoc (perm s.symm) (perm s), ss, one_mul]

/-- There is a complete minimizing pivot sequence for every score, even
when the active diagonal is zero or several pivots tie. -/
theorem lu_exists (inv : IsUnit A) (score : PivotScore n) (k : ℕ) (le : k ≤ n) :
    ∃ σ τ L B, LUTrace score A k σ τ L B := by
  induction k with
  | zero => exact ⟨_, _, _, _, .start⟩
  | succ k ih =>
    let q : Fin n := ⟨k, le⟩
    obtain ⟨σ, τ, L, B, tr⟩ := ih (by omega)
    obtain ⟨_, _, upper, unit⟩ := tr.correct inv
    obtain ⟨j, hj⟩ := Through.nonempty (q := q) upper unit
    obtain ⟨qj, bit⟩ := (mem_filter.mp hj).2
    have ex : (pivots B q).Nonempty :=
      ⟨(j, q), mem_filter.mpr ⟨mem_univ _, qj, le_rfl, bit⟩⟩
    obtain ⟨⟨r, c⟩, valid, best⟩ := exists_min_image _ (score B q) ex
    exact ⟨_, _, _, _, .step tr valid best⟩

/-- At termination this is the claimed PLU relation with independent row
and column permutations and unit diagonals on both factors. -/
theorem tuned_lu (inv : IsUnit A) (score : PivotScore n) :
    ∃ σ τ L U, LUTrace score A n σ τ L U ∧ perm σ * A * perm τ = L * U ∧
      Lower L ∧ Through U n := by
  obtain ⟨σ, τ, L, U, tr⟩ := lu_exists inv score n le_rfl
  obtain ⟨eq, lower, upper, _⟩ := tr.correct inv
  exact ⟨σ, τ, L, U, tr, eq, lower.lower, upper⟩

/-- End-to-end tuned synthesis by two ordinary fast triangular passes.
Only the explicitly displayed final wire permutation is uncharged. -/
theorem tuned_synthesis (inv : IsUnit A) (score : PivotScore n) :
    ∃ σ τ L U ls us ws, LUTrace score A n σ τ L U ∧
      FastRun 0 L ls 0 1 ∧ FastRun 0 U.transpose us 0 1 ∧
      List.length ws = us.length + ls.length ∧ A = perm (σ.symm.trans τ.symm) * circuitParity ws := by
  obtain ⟨σ, τ, L, U, tr, eq, lower, upper⟩ := tuned_lu inv score
  obtain ⟨ls, hl, ll⟩ := fast_triangular lower
  obtain ⟨us, hu, uu⟩ := fast_upper upper
  rw [← ll, ← uu] at eq
  obtain ⟨ws, size, out⟩ := defer_permutations σ τ A _ _ eq
  exact ⟨σ, τ, L, U, ls, us, ws, tr, hl, hu, by simpa using size, out⟩

end QatlibQuantumCircuits.GreedyCnot22
