module

public import QatlibQuantumCircuits.Papers.DepthOpt12.MeetInMiddle

/-!
# Bounded meet-in-the-middle search with exact layer witnesses

Amy, Maslov, Mosca and Roetteler, arXiv:1206.0758v3, §3, p. 6.
Search depth zero first and stop at the stated cap, including an odd final depth.
The finite lists below retain words for reconstruction. They specify the search
and make no claim about the cost of the sorted implementation in §5.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DepthOpt12

variable {G : Type*} [Group G]

/-- All ordered words of a specified length over the finite list of complete layers. -/
def words (layers : List G) : ℕ → List (List G)
  | 0 => [[]]
  | d + 1 => layers.flatMap fun g => (words layers d).map (g :: ·)

/-- Enumeration records the layers in product order, including the empty product. -/
theorem mem_words (layers : List G) (d : ℕ) (w : List G) :
    w ∈ words layers d ↔ w.length = d ∧ ∀ g ∈ w, g ∈ layers := by
  induction d generalizing w with
  | zero => cases w <;> simp [words]
  | succ d ih => cases w <;> simp [words, ih, and_assoc, and_left_comm, and_comm]

/-- The half-word table is indexed by the allowed complete layers. -/
def allowed (layers : List G) : Set G := {g | g ∈ layers}

/-- A table entry with its actual word is equivalent to the exact-depth predicate. -/
theorem depth_iff_word (layers : List G) (d : ℕ) (U : G) :
    U ∈ depthSet (allowed layers) d ↔ ∃ w ∈ words layers d, w.prod = U := by
  simp only [depthSet, allowed, Set.mem_ofPred_eq, mem_words, and_assoc]

/-- Neither table contains words longer than the ceiling of half the search cap. -/
theorem half_table_bound {d cap : ℕ} (h : d ≤ cap) :
    d / 2 ≤ (cap + 1) / 2 ∧ d - d / 2 ≤ (cap + 1) / 2 := by omega

variable [DecidableEq G]

/-- Retain the two words that collide, so the search can return a circuit directly. -/
def matchesAt (layers : List G) (U : G) (d : ℕ) : List (List G × List G) :=
  (words layers (d / 2)).flatMap fun pre =>
    ((words layers (d - d / 2)).filter fun post =>
      decide (pre.prod⁻¹ * U = post.prod)).map fun post => (pre, post)

/-- A collision consists of two admissible halves with the stated inverse translation. -/
theorem mem_matchesAt (layers : List G) (U : G) (d : ℕ) (a b : List G) :
    (a, b) ∈ matchesAt layers U d ↔
      a ∈ words layers (d / 2) ∧ b ∈ words layers (d - d / 2) ∧ a.prod⁻¹ * U = b.prod := by
  simp [matchesAt]

/-- The executable table at depth `d` is empty exactly when that depth is impossible. -/
theorem matchesAt_empty (layers : List G) (U : G) (d : ℕ) :
    matchesAt layers U d = [] ↔ U ∉ depthSet (allowed layers) d := by
  have hs := split_iff (allowed layers) (d / 2) (d - d / 2) U
  rw [Nat.add_sub_of_le (Nat.div_le_self _ _)] at hs
  rw [hs]
  constructor
  · rintro h ⟨V, hv, W, hw, eq⟩
    obtain ⟨a, ha, rfl⟩ := (depth_iff_word _ _ _).mp hv
    obtain ⟨b, hb, rfl⟩ := (depth_iff_word _ _ _).mp hw
    have hit := (mem_matchesAt layers U d a b).mpr ⟨ha, hb, eq⟩
    simp [h] at hit
  · intro h
    by_contra ne
    obtain ⟨⟨a,b⟩, hit⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨ha, hb, eq⟩ := (mem_matchesAt _ _ _ _ _).mp hit
    exact h ⟨a.prod, (depth_iff_word _ _ _).mpr ⟨a, ha, rfl⟩,
      b.prod, (depth_iff_word _ _ _).mpr ⟨b, hb, rfl⟩, eq⟩

/-- Search exactly the depths from zero through the cap, stopping at the first match. -/
def search (layers : List G) (U : G) : ℕ → Option (List G)
  | 0 => ((matchesAt layers U 0).head?).map fun (a,b) => a ++ b
  | d + 1 => (search layers U d).orElse fun _ =>
      ((matchesAt layers U (d + 1)).head?).map fun (a,b) => a ++ b

/-- Failure excludes every feasible length through the cap, including depth zero. -/
theorem search_none (layers : List G) (U : G) (cap : ℕ) :
    search layers U cap = none ↔ ∀ d ≤ cap, U ∉ depthSet (allowed layers) d := by
  induction cap with
  | zero => simp [search, matchesAt_empty]
  | succ n ih =>
    rw [search]
    cases h : search layers U n with
    | none =>
      have prev := ih.mp h
      simp only [Option.orElse_none, Option.map_eq_none_iff, List.head?_eq_none_iff, matchesAt_empty]
      exact ⟨fun last d hd => if eq : d = n + 1 then eq.symm ▸ last else prev d (by omega),
        fun all => all _ le_rfl⟩
    | some w =>
      constructor
      · intro he; cases he
      · intro he
        have := ih.mpr fun d hd => he d (by omega)
        simp [h] at this

/-- A returned circuit is feasible, within budget, and no shorter circuit implements U. -/
def optimal (layers : List G) (U : G) (cap : ℕ) (w : List G) : Prop :=
  w.length ≤ cap ∧ (∀ g ∈ w, g ∈ layers) ∧ w.prod = U ∧
  ∀ d < w.length, U ∉ depthSet (allowed layers) d

private theorem first_match {layers : List G} {U : G} {d : ℕ} {w : List G}
    (prev : ∀ k < d, U ∉ depthSet (allowed layers) k)
    (hit : ((matchesAt layers U d).head?).map (fun (a,b) => a ++ b) = some w) :
    optimal layers U d w := by
  obtain ⟨⟨a,b⟩, he, rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨ha,hb,eq⟩ := (mem_matchesAt _ _ _ _ _).mp (List.mem_of_head? he)
  obtain ⟨la,ma⟩ := (mem_words _ _ _).mp ha
  obtain ⟨lb,mb⟩ := (mem_words _ _ _).mp hb
  have hl : (a ++ b).length = d := by rw [List.length_append, la, lb]; omega
  refine ⟨hl.le, ?_, ?_, hl.symm ▸ prev⟩
  · intro g hg
    exact (List.mem_append.mp hg).elim (ma g) (mb g)
  · rw [List.prod_append, ← eq, mul_inv_cancel_left]

/-- Every result reconstructs a minimum-depth word of the allowed layers. -/
theorem search_optimal {layers : List G} {U : G} {cap : ℕ} {w : List G}
    (h : search layers U cap = some w) : optimal layers U cap w := by
  induction cap with
  | zero => exact first_match (by intro k hk; omega) h
  | succ n ih =>
    rw [search] at h
    cases hs : search layers U n with
    | none =>
      rw [hs] at h
      exact first_match (fun k hk => (search_none _ _ _).mp hs k (by omega)) h
    | some v =>
      rw [hs] at h
      change some v = some w at h
      cases h
      obtain ⟨hn, ok⟩ := ih hs
      exact ⟨Nat.le_succ_of_le hn, ok⟩

end QatlibQuantumCircuits.DepthOpt12
