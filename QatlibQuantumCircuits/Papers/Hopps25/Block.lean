module

public import QatlibQuantumCircuits.Papers.Hopps25.Lexicographic
public import QatlibQuantumCircuits.Papers.Hopps25.Uniform

/-!
# A checked local rewrite

A block records a concrete list of CNOT layers. The cost of a sequence
of blocks is measured with a barrier between blocks. These numbers are
upper bounds when further inter-block commutation is allowed.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.Hopps25.Block

open BinaryCircuit CnotHoles23
open Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CircuitLang.QueryWords

structure Piece (n : ℕ) (H : Type*) where
  word : Word (Fin n) H
  layers : Layers (Fin n)

variable {n : ℕ} {H : Type*} (G : SimpleGraph (Fin n)) (s : Bool)
  {p q r : Piece n H}

def ValidPiece (p : Piece n H) : Prop :=
  Legal G false p.layers ∧ cnotList p.word = p.layers.flatten

def extractJob (p : Piece n H) : Job (Fin n) H :=
  ⟨G,1,circuitParity (cnotList p.word),records p.word 1⟩

theorem incumbent (h : ValidPiece G p) : (extractJob G p).Realizes p.word := by
  exact ⟨by rw [h.2]; exact h.1.flatten_edges, mul_one _, List.Perm.refl _⟩

theorem feasible (h : ValidPiece G p) : Solution (extractJob G p) false p.layers :=
  ⟨h.1,(accepts_iff ..).mpr ⟨_,h.2,incumbent G h⟩⟩

def Optimal (p q : Piece n H) : Prop :=
  Best (extractJob G p) s q.layers ∧ cnotList q.word = q.layers.flatten ∧
    (extractJob G p).Realizes q.word

def Improves (p q : Piece n H) : Prop :=
  (∀ δ θ ψ, Run 1 (program p.word δ θ) ψ = Run 1 (program q.word δ θ) ψ) ∧
    primary s q.layers ≤ primary s p.layers ∧
    (primary s q.layers = primary s p.layers → secondary s q.layers ≤ secondary s p.layers)

theorem improve (h : ValidPiece G p) (ho : Optimal G s p q) :
    ValidPiece G q ∧ Improves s p q :=
  ⟨⟨ho.1.1.1,ho.2.1⟩,substitute (incumbent G h) ho.2.2 rfl,ho.1.2 _ (feasible G h)⟩

theorem context (h : Improves s p q) (l t : Circuit (Reg n))
    (δ θ : H → ℝ) (ψ : QState (Reg n)) :
    Run 1 (l ++ program p.word δ θ ++ t) ψ = Run 1 (l ++ program q.word δ θ ++ t) ψ := by
  rw [run_append,run_append,run_append,run_append,h.1]

variable [DecidableRel G.Adj]

instance jobDec (p : Piece n H) : DecidableRel (extractJob G p).graph.Adj :=
  inferInstanceAs (DecidableRel G.Adj)

/-- Use the current primary cost as the horizon. Even an empty block
provides its own feasible upper bound. -/
theorem optimize (h : ValidPiece G p) :
    ∃ q, Optimal G s p q ∧ solve (extractJob G p) s (primary s p.layers) =
      some (primary s q.layers,secondary s q.layers) := by
  obtain ⟨ls,hb,he⟩ := solves (extractJob G p) s (feasible G h) le_rfl
  obtain ⟨w,hw,hv⟩ := (accepts_iff ..).mp hb.1.2
  exact ⟨⟨w,ls⟩,⟨hb,hw,hv⟩,he⟩

theorem optimality_check (h : ValidPiece G p) :
    solve (extractJob G p) s (primary s p.layers) =
      some (primary s p.layers,secondary s p.layers) ↔ Best (extractJob G p) s p.layers := by
  obtain ⟨q,hq,he⟩ := optimize G s h
  have hf := feasible G h
  rw [he,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨ha,hb⟩
    exact ⟨hf,fun ls hl => by rw [← ha,← hb]; exact hq.1.2 _ hl⟩
  · intro hb
    have ha := hb.2 _ hq.1.1
    have hc := hq.1.2 _ hf
    have he := le_antisymm hc.1 ha.1
    exact ⟨he,le_antisymm (hc.2 he) (ha.2 he.symm)⟩

end QatlibQuantumCircuits.Hopps25.Block
