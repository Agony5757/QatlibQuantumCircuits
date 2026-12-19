module

public import QatlibQuantumCircuits.Papers.DepthOpt12.Collision
public import QatlibQuantumCircuits.Papers.DepthOpt12.LayerSearch

/-!
# Ordered meet-in-the-middle with reconstruction

Only two sorted half tables are joined for a given depth. The Cartesian
definition from BoundedSearch is used in the proof of equivalence, never
in the generated lookup. The scan includes zero and stops at the given cap.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DepthOpt12.Ordered

variable {G : Type*} [Group G]

/-- Records of inverse-prefix translates, in the original product order. -/
def left (L : List G) (U : G) (d : ℕ) : List (Record G) :=
  (words L (d/2)).map fun w => (w.prod⁻¹ * U,w)

/-- Suffix products paired with witnesses. -/
def right (L : List G) (d : ℕ) : List (Record G) :=
  (words L (d-d/2)).map fun w => (w.prod,w)

theorem sizes (L : List G) (U : G) (d : ℕ) :
    (left L U d).length = L.length^(d/2) ∧ (right L d).length = L.length^(d-d/2) := by
  simp [left,right,word_count]

/-- Expansion cost with a fresh recursive expansion per first letter, including
one extension and traversal charge per generated record. -/
def generate (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => b * generate b n + 3 * b^(n+1)

/-- List generation, products from scratch, translation and payload writes.
Two extra key operations cover the inverse and target multiplication. -/
def buildWork (b d : ℕ) := generate b d + (d+3)*b^d

variable [LinearOrder G]

/-- Candidate reconstruction is by concatenation of the returned halves. -/
def probe (L : List G) (U : G) (d : ℕ) : Option (List G) × ℕ :=
  let hit := collide (left L U d) (right L d)
  (hit.1.map (fun p => p.1 ++ p.2),
    hit.2 + buildWork L.length (d/2) + buildWork L.length (d-d/2) + d + 1)

theorem matches_iff (L : List G) (U : G) (d : ℕ) (z : Hit G) :
    Matches (left L U d) (right L d) z ↔ z ∈ matchesAt L U d := by
  obtain ⟨a,b⟩ := z
  rw [mem_matchesAt]
  simp only [Matches,left,right,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨_,⟨w,hw,rfl,rfl⟩,v,hv,eq,rfl⟩
    exact ⟨hw,hv,eq.symm⟩
  · rintro ⟨ha,hb,he⟩
    exact ⟨_,⟨a,ha,rfl,rfl⟩,b,hb,he.symm,rfl⟩

theorem probe_none (L : List G) (U : G) (d : ℕ) :
    (probe L U d).1 = none ↔ U ∉ depthSet (allowed L) d := by
  simp only [probe,Option.map_eq_none_iff,(collide_spec _ _).2,matches_iff,← matchesAt_empty]
  exact ⟨fun h => List.eq_nil_iff_forall_not_mem.mpr h, fun h z => by simp [h]⟩

theorem first_hit {L : List G} {U : G} {d : ℕ} {w : List G}
    (prev : ∀ k < d, U ∉ depthSet (allowed L) k)
    (hit : (probe L U d).1 = some w) : optimal L U d w := by
  obtain ⟨⟨a,b⟩,he,rfl⟩ := Option.map_eq_some_iff.mp hit
  have hm := (matches_iff L U d _).mp ((collide_spec _ _).1 _ he)
  obtain ⟨ha,hb,eq⟩ := (mem_matchesAt _ _ _ _ _).mp hm
  obtain ⟨la,ma⟩ := (mem_words _ _ _).mp ha
  obtain ⟨lb,mb⟩ := (mem_words _ _ _).mp hb
  have hl : (a ++ b).length = d := by rw [List.length_append,la,lb]; omega
  refine ⟨hl.le,?_,?_,hl.symm ▸ prev⟩
  · intro g hg
    exact (List.mem_append.mp hg).elim (ma g) (mb g)
  · rw [List.prod_append,← eq,mul_inv_cancel_left]

/-- Advance only if all previous depths have failed. -/
def scan (L : List G) (U : G) : ℕ → Option (List G) × ℕ
  | 0 => probe L U 0
  | n+1 =>
    let prev := scan L U n
    match prev.1 with
    | some w => (some w, prev.2+1)
    | none =>
      let next := probe L U (n+1)
      (next.1,prev.2+next.2+1)

/-- The search is complete through the supplied bound. -/
theorem scan_none (L : List G) (U : G) (cap : ℕ) :
    (scan L U cap).1 = none ↔ ∀ d ≤ cap, U ∉ depthSet (allowed L) d := by
  induction cap with
  | zero => simp [scan,probe_none]
  | succ n ih =>
    rw [scan]
    cases e : (scan L U n).1 with
    | none =>
      have hp := ih.mp e
      simp only [probe_none]
      exact ⟨fun h d hd => if eq : d=n+1 then eq.symm ▸ h else hp _ (by omega),
        fun h => h _ le_rfl⟩
    | some w =>
      constructor
      · simp
      · intro h
        have f := ih.mpr fun k hk => h k (by omega)
        rw [e] at f
        contradiction

/-- No valid layer word of smaller depth reaches this target. -/
theorem scan_optimal {L : List G} {U : G} {cap : ℕ} {w : List G}
    (h : (scan L U cap).1 = some w) : optimal L U cap w := by
  induction cap with
  | zero => exact first_hit (by intro k hk; omega) h
  | succ n ih =>
    rw [scan] at h
    cases hs : (scan L U n).1 with
    | none =>
      exact first_hit (fun k hk => (scan_none _ _ _).mp hs k (by omega)) (by simpa [hs] using h)
    | some v =>
      have hv := ih (by simpa [hs] using h)
      exact ⟨hv.1.trans (Nat.le_succ _),hv.2⟩

end QatlibQuantumCircuits.DepthOpt12.Ordered
