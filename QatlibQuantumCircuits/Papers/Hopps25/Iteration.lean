module

public import QatlibQuantumCircuits.Papers.Hopps25.Partition

/-!
# Iterated partitions, samples and stopping

The certificate permits arbitrary choices of subblocks at every round.
A sampled interval has its own rotation and layer boundaries. No
assumption about the distribution of the samples is needed.
-/

@[expose] public section

namespace QatlibQuantumCircuits.Hopps25.Block

variable {n : ℕ} {H : Type*} {G : SimpleGraph (Fin n)} {s : Bool}

inductive Pass (G : SimpleGraph (Fin n)) (s : Bool) : Piece n H → Piece n H → Prop
  | full {ps qs : List (Piece n H)} (hv : ∀ p ∈ ps, ValidPiece G p)
      (h : List.Forall₂ (Optimal G s) ps qs) : Pass G s (stitch ps) (stitch qs)
  | sample (l p q r : Piece n H) (hl : ValidPiece G l) (hp : ValidPiece G p)
      (hr : ValidPiece G r) (h : Optimal G s p q) :
      Pass G s (join l (join p r)) (join l (join q r))

theorem Pass.correct {p q : Piece n H} (h : Pass G s p q) :
    ValidPiece G q ∧ Improves s p q := by
  cases h with
  | full hv h => exact independent hv h
  | sample l p q r hl hp hr h =>
    obtain ⟨hv,hi⟩ := improve G s hp h
    exact ⟨join_valid hl (join_valid hv hr),
      (Improves.refl s l).join (hi.join (.refl s r))⟩

def iterate (f : ℕ → Piece n H → Option (Piece n H)) :
    ℕ → Piece n H → Piece n H × ℕ
  | 0,p => (p,0)
  | k+1,p =>
    match f k p with
    | none => (p,0)
    | some q =>
      let ans := iterate f k q
      (ans.1,ans.2+1)

theorem iterate_sound {f : ℕ → Piece n H → Option (Piece n H)}
    (hf : ∀ k p q, ValidPiece G p → f k p = some q → Pass G s p q)
    (k : ℕ) (p : Piece n H) (hp : ValidPiece G p) :
    ValidPiece G (iterate f k p).1 ∧ Improves s p (iterate f k p).1 ∧ (iterate f k p).2 ≤ k := by
  induction k generalizing p with
  | zero => exact ⟨hp,.refl s p,le_rfl⟩
  | succ k ih =>
    rw [iterate]
    cases he : f k p with
    | none => exact ⟨hp,.refl s p,Nat.zero_le _⟩
    | some q =>
      obtain ⟨hv,hi⟩ := (hf k p q hp he).correct
      obtain ⟨ht,hc,hl⟩ := ih q hv
      exact ⟨ht,hi.trans hc,Nat.succ_le_succ hl⟩

/-- Two independent budgets. Either phase can stop early by returning none. -/
theorem two_phases {f g : ℕ → Piece n H → Option (Piece n H)}
    (hf : ∀ k p q, ValidPiece G p → f k p = some q → Pass G s p q)
    (hg : ∀ k p q, ValidPiece G p → g k p = some q → Pass G s p q)
    (a b : ℕ) (p : Piece n H) (hp : ValidPiece G p) :
    let q := iterate f a p
    let r := iterate g b q.1
    ValidPiece G r.1 ∧ Improves s p r.1 ∧ q.2 + r.2 ≤ a+b := by
  obtain ⟨hq,h₁,h₂⟩ := iterate_sound hf a p hp
  obtain ⟨hr,h₃,h₄⟩ := iterate_sound hg b _ hq
  exact ⟨hr,h₁.trans h₃,Nat.add_le_add h₂ h₄⟩

end QatlibQuantumCircuits.Hopps25.Block
