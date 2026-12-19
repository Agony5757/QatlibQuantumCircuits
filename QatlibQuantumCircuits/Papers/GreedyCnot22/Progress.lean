module

public import QatlibQuantumCircuits.Papers.GreedyCnot22.Termination

/-!
# Monotone progress along any continuation of Algorithm 1

Goubault de Brugière et al., arXiv:2201.06508v1, §3.3. A target that
has lost its leading one cannot reappear with that leading one later.
This remains true when later entries in the row are changed again.
-/

@[expose] public section

namespace QatlibQuantumCircuits.GreedyCnot22

open BinaryCircuit

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) (ZMod 2)
variable {A B : Matrix (Fin n) (Fin n) (ZMod 2)} {q k i : Fin n} {g : Cnot (Fin n)}

/-- A finite sequence of legal steps, possibly stopping before termination. -/
inductive Later : Mat → Mat → Prop
  | refl (A : Mat) : Later A A
  | next {A B : Mat} {q : Fin n} {g : Cnot (Fin n)}
      (h : Step A q g) (rest : Later (g.parity * A) B) : Later A B

/-- Columns before k are finished. -/
def Before (A : Mat) (k : Fin n) : Prop := ∀ c < k, ∀ i, c < i → A i c = 0

/-- A new pivot cannot precede the finished columns. -/
theorem Step.not_earlier (step : Step A q g) (pre : Before A k) : k ≤ q := by
  obtain ⟨j, qj, e⟩ := step.first.live
  exact le_of_not_gt fun lt => zero_ne_one ((pre q lt j qj).symm.trans e)

/-- The ordered row update preserves all finished columns. -/
theorem Step.before (step : Step A q g) (pre : Before A k) :
    Before (g.parity * A) k := by
  intro c hc i hci
  by_cases hi : i = g.target
  · subst i
    exact step.clears c (hc.le.trans (step.not_earlier pre))
  · rw [step.other hi]
    exact pre c hc i hci

/-- A row that still has a one in column k was never targeted after
the preceding columns were cleared. Hence its complete row is unchanged. -/
theorem Later.row_eq (later : Later A B) (pre : Before A k) (bit : B i k = 1) :
    B i = A i := by
  induction later with
  | refl => rfl
  | @next A B q g step _ ih =>
    have same := ih (step.before pre) bit
    have hbit : (g.parity * A) i k = 1 := (congrFun same k).symm.trans bit
    have ne : i ≠ g.target := by
      intro hi
      subst i
      exact zero_ne_one ((step.clears k (step.not_earlier pre)).symm.trans hbit)
    exact same.trans (step.other ne)

/-- A zero prefix in one row remains zero throughout the computation,
even if other rows still have live columns in that prefix. -/
theorem Later.zero_prefix (later : Later A B) {endCol : ℕ}
    (zero : ∀ c : Fin n, c.val < endCol → A i c = 0) :
    ∀ c : Fin n, c.val < endCol → B i c = 0 := by
  induction later with
  | refl => exact zero
  | @next A B q g step _ ih =>
    apply ih
    intro c hc
    by_cases eq : i = g.target
    · subst i
      have hq : endCol ≤ q.val := le_of_not_gt fun lt =>
        zero_ne_one ((zero q lt).symm.trans step.pivot.2.1)
      exact step.clears c (Fin.le_def.mpr (hc.le.trans hq))
    · rw [step.other eq]
      exact zero c hc

/-- Below the pivot all entries at the two participants agree, including
the pivot itself. -/
theorem Step.common (step : Step A q g) (c : Fin n) (hc : c ≤ q) :
    A g.control c = A g.target c := by
  rcases hc.eq_or_lt with rfl | lt
  · exact step.pivot.1.trans step.pivot.2.1.symm
  · exact (step.first.before c lt _ (lt.trans_le step.pivot.2.2.1)).trans
      (step.first.before c lt _ (lt.trans step.pivot.2.2.2)).symm

/-- No later pair can agree with the original control through the column
just before a disagreement. At most that control still has the prefix. -/
theorem Step.prefix_unique (step : Step A q g) {d : Fin n} (qd : q < d)
    (diff : A g.control d ≠ A g.target d) (later : Later (g.parity * A) B)
    (same : ∀ c < d, B i c = A g.control c) : i = g.control := by
  have bit : B i q = 1 := (same q qd).trans step.pivot.1
  have row := later.row_eq (step.before (k := q) step.first.before) bit
  have nt : i ≠ g.target := by
    intro e
    subst i
    exact zero_ne_one ((step.clears q le_rfl).symm.trans ((congrFun row q).symm.trans bit))
  have eq : B i = A i := row.trans (step.other nt)
  have result := selected_prefix (i := g.control) (j := g.target)
    (by simp [step.pair]) (by simp [step.pair]) g.distinct diff i
    (fun c hc => (congrFun eq c).symm.trans (same c hc))
  exact result.resolve_right nt

end QatlibQuantumCircuits.GreedyCnot22
