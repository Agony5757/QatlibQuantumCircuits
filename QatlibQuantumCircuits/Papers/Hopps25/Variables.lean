module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import QatlibQuantumCircuits.Papers.Hopps25.TestBits

/-!
# The Boolean domains of the SAT formulation

Counts are for named variables before propagation, with K transitions,
K+1 parity boundaries and no solver-generated auxiliary clauses.
-/

@[expose] public section

namespace QatlibQuantumCircuits.Hopps25.Storage

open BinaryCircuit CnotHoles23

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

def restrict : {b : Mask V // Supported G b} ≃ (G.Dart → Bool) where
  toFun b e := b.val e.toProd
  invFun f := ⟨fun e => if h : G.Adj e.1 e.2 then f ⟨e,h⟩ else false,by
    intro e he
    by_contra hn
    simp [hn] at he⟩
  left_inv b := by
    apply Subtype.ext
    funext e
    dsimp
    split
    · rfl
    · rename_i hn
      exact (Bool.eq_false_iff.mpr (fun h => hn (b.property e h))).symm
  right_inv f := by
    funext e
    simp

abbrev Main (K : ℕ) := (Fin K × G.Dart) ⊕ (Fin (K+1) × V × V)
abbrev Extra (K : ℕ) := (Fin K × Fin K) ⊕ (Fin K × G.Dart)

def baseBits (K n e : ℕ) := K*(2*e) + (K+1)*(n*n)
def extraBits (K e : ℕ) := K*K + K*(2*e)

variable [Fintype V]

theorem main_vars (K : ℕ) :
    Fintype.card (Main G K) = baseBits K (Fintype.card V) G.edgeFinset.card := by
  simp [Main,baseBits,G.dart_card_eq_twice_card_edges]

theorem aux_vars (K : ℕ) :
    Fintype.card (Extra G K) = extraBits K G.edgeFinset.card := by
  simp [Extra,extraBits,G.dart_card_eq_twice_card_edges]

theorem full_assignments (K : ℕ) :
    Nat.card ((Main G K ⊕ Extra G K) → Bool) =
      2^(baseBits K (Fintype.card V) G.edgeFinset.card + extraBits K G.edgeFinset.card) := by
  rw [Nat.card_fun,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_sum,main_vars,aux_vars]
  rfl

variable [DecidableEq V]

/-- The finite evaluator fixes the initial boundary, and its raw masks also
have slots for forbidden edges. These extra positions must be false. -/
theorem padded_assignments (K : ℕ) :
    Fintype.card (Fin K → Cell V) = 2^(K*(2*(Fintype.card V * Fintype.card V))) := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,
    Fintype.card_congr (Matrix.of.symm : Mat V ≃ (V → V → F))]
  simp [Mask,F,ZMod.card,← pow_mul,← pow_add]
  ring

end QatlibQuantumCircuits.Hopps25.Storage
