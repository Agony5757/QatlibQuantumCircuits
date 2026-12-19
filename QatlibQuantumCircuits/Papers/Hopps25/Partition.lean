module

public import QatlibQuantumCircuits.Papers.Hopps25.Block

/-!
# Independent block solves and sequential reassembly
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.Hopps25.Block

open BinaryCircuit CnotHoles23
open Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CircuitLang.QueryWords

variable {n : ℕ} {H : Type*} {G : SimpleGraph (Fin n)} {s : Bool}
  {p q r t : Piece n H}

def join (p q : Piece n H) : Piece n H := ⟨p.word ++ q.word,p.layers ++ q.layers⟩

def stitch : List (Piece n H) → Piece n H
  | [] => ⟨[],[]⟩
  | p::ps => join p (stitch ps)

theorem join_valid (hp : ValidPiece G p) (hq : ValidPiece G q) : ValidPiece G (join p q) := by
  refine ⟨?_,by simp [join,hp.2,hq.2]⟩
  intro gs hg
  exact (List.mem_append.mp hg).elim (hp.1 _) (hq.1 _)

theorem stitch_valid {ps : List (Piece n H)} (hp : ∀ p ∈ ps, ValidPiece G p) :
    ValidPiece G (stitch ps) := by
  induction ps with
  | nil => exact ⟨by simp [stitch,Legal],rfl⟩
  | cons p ps ih =>
    exact join_valid (hp p List.mem_cons_self)
      (ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)))

theorem cost_add (s : Bool) (p q : Piece n H) :
    primary s (join p q).layers = primary s p.layers + primary s q.layers := by
  cases s <;> simp [primary,join]

theorem concat (p q : Piece n H) (δ θ : H → ℝ) :
    program (join p q).word δ θ = program p.word δ θ ++ program q.word δ θ := by
  simp [program,physical,join]

theorem Improves.refl (s : Bool) (p : Piece n H) : Improves s p p :=
  ⟨fun _ _ _ => rfl,le_rfl,fun _ => le_rfl⟩

theorem Improves.trans (h : Improves s p q) (h' : Improves s q r) : Improves s p r := by
  refine ⟨fun δ θ ψ => (h.1 δ θ ψ).trans (h'.1 δ θ ψ),h'.2.1.trans h.2.1,?_⟩
  intro he
  have h₁ := h.2.1
  have h₂ := h'.2.1
  exact (h'.2.2 (by omega)).trans (h.2.2 (by omega))

theorem Improves.join (h : Improves s p q) (h' : Improves s r t) :
    Improves s (Block.join p r) (Block.join q t) := by
  refine ⟨fun δ θ ψ => ?_,?_,?_⟩
  · rw [concat,concat,run_append,run_append,h.1,h'.1]
  · rw [cost_add,cost_add]
    exact Nat.add_le_add h.2.1 h'.2.1
  · rw [cost_add,cost_add,secondary,secondary,cost_add,cost_add]
    have hp := h.2.1
    have hr := h'.2.1
    intro he
    exact Nat.add_le_add (h.2.2 (by omega)) (h'.2.2 (by omega))

/-- No output agreement between distinct jobs is needed. Every list of
independently chosen optima, indexed in input order, is sound. -/
theorem independent {ps qs : List (Piece n H)} (hp : ∀ p ∈ ps, ValidPiece G p)
    (h : List.Forall₂ (Optimal G s) ps qs) :
    ValidPiece G (stitch qs) ∧ Improves s (stitch ps) (stitch qs) := by
  induction h with
  | nil => exact ⟨by simp [ValidPiece,stitch,Legal,cnotList],.refl _ _⟩
  | cons h _ ih =>
    obtain ⟨ha,hb⟩ := improve G s (hp _ List.mem_cons_self) h
    obtain ⟨hc,hd⟩ := ih (fun p hp' => hp p (List.mem_cons_of_mem _ hp'))
    exact ⟨join_valid ha hc,hb.join hd⟩

theorem parallel [DecidableRel G.Adj] (s : Bool) (ps : List (Piece n H))
    (hp : ∀ p ∈ ps, ValidPiece G p) : ∃ qs, List.Forall₂ (Optimal G s) ps qs := by
  induction ps with
  | nil => exact ⟨[],.nil⟩
  | cons p ps ih =>
    obtain ⟨q,hq,_⟩ := optimize G s (hp _ List.mem_cons_self)
    obtain ⟨qs,hqs⟩ := ih (fun p h => hp p (List.mem_cons_of_mem _ h))
    exact ⟨q::qs,.cons hq hqs⟩

end QatlibQuantumCircuits.Hopps25.Block
