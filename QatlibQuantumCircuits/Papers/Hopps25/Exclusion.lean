module

public import QatlibQuantumCircuits.Papers.Hopps25.Capacity
public import QatlibQuantumCircuits.Papers.CnotHoles23.RowCertificate

/-!
# Small-instance exclusion certificates

An overapproximation of the admissible layers suffices for a negative
certificate. Entries in a layer are applied by elementary row addition.
-/

@[expose] public section

namespace QatlibQuantumCircuits.Hopps25.Exclusion

open BinaryCircuit CnotHoles23

variable {V H : Type*} [Fintype V] [DecidableEq V]

def pending (A : Mat V) (rs : List (Bits V)) :=
  rs.filter fun r => decide (r ∉ Finset.univ.image (fun i => A i))

omit [DecidableEq V] in
theorem pending_mem (A : Mat V) (rs : List (Bits V)) (r : Bits V) :
    r ∈ pending A rs ↔ r ∈ rs ∧ ¬ ∃ i, A i = r := by simp [pending]

def test (B : Mat V) (moves : Layers V) :
    ℕ → ℕ → Mat V → List (Bits V) → Bool
  | 0,_,A,rs => decide (A = B) && (pending A rs).isEmpty
  | d+1,c,A,rs => (decide (A = B) && (pending A rs).isEmpty) ||
    moves.any (fun gs => decide (gs.length ≤ c) &&
      test B moves d (c - gs.length) (Check.rows A gs) (pending A rs))

def Covers (G : SimpleGraph V) (moves : Layers V) :=
  ∀ gs, gs ≠ [] → Clean gs → (∀ g ∈ gs, G.Adj g.control g.target) → gs ∈ moves

theorem stop {B A : Mat V} {rs : List (Bits V)} (he : A = B)
    (h : ∀ r ∈ rs, Visits A [] r) : (decide (A = B) && (pending A rs).isEmpty) = true := by
  have hp : pending A rs = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r hr
    obtain ⟨hm,hn⟩ := (pending_mem ..).mp hr
    exact hn ((visits_nil ..).mp (h _ hm))
  rw [hp]; simp [he]

theorem complete {G : SimpleGraph V} {moves : Layers V} (ha : Covers G moves)
    {d c : ℕ} {ls : Layers V} {B A : Mat V} {rs : List (Bits V)}
    (hl : Legal G false ls) (hd : ls.length ≤ d) (hc : ls.flatten.length ≤ c)
    (he : circuitParity ls.flatten * A = B)
    (ht : ∀ r ∈ rs, Visits A ls.flatten r) : test B moves d c A rs = true := by
  induction d generalizing c ls A rs with
  | zero =>
    obtain rfl : ls = [] := by simpa using hd
    exact stop (by simpa [circuitParity] using he) ht
  | succ d ih =>
    rw [test,Bool.or_eq_true]
    cases ls with
    | nil => exact Or.inl (stop (by simpa [circuitParity] using he) ht)
    | cons gs ls =>
      obtain ⟨⟨ho,hg⟩,hl⟩ := (legal_cons ..).mp hl
      rw [List.flatten_cons,List.length_append] at hc
      rw [List.length_cons] at hd
      rw [List.flatten_cons,circuitParity_append,Matrix.mul_assoc] at he
      right
      apply List.any_eq_true.mpr
      refine ⟨gs,ha gs ho.1 ho.2.1 hg,Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true (by omega),?_⟩⟩
      rw [Check.rows_eq]
      apply ih hl (by omega) (by omega) he
      intro r hr
      obtain ⟨hm,hn⟩ := (pending_mem ..).mp hr
      have hv := ht r hm
      rw [List.flatten_cons,visits_append,ho.2.1.visits] at hv
      rcases hv with (e|⟨i,rfl⟩)|h
      · exact False.elim (hn e)
      · exact visits_first _ _ _
      · exact h

theorem exclude {J : Job V H} {moves : Layers V} (ha : Covers J.graph moves)
    {d c : ℕ} (ht : test J.goal moves d c J.start (J.terms.map Prod.snd) = false)
    {ls : Layers V} (hl : Solution J false ls) (hd : ls.length ≤ d) (hc : ls.flatten.length ≤ c) :
    False := by
  rw [complete ha hl.1 hd hc hl.2.2.1 (by
    intro r hr
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    exact hl.2.2.2 p hp)] at ht
  contradiction

end QatlibQuantumCircuits.Hopps25.Exclusion
