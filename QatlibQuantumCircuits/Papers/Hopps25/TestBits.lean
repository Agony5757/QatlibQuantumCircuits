module

public import QatlibQuantumCircuits.Papers.Hopps25.Dual

/-!
# Boolean evaluation of the finite constraints

All quantifiers range over finite domains. The bit-vector checks require
no solver trust assumption or proof by native code.
-/

@[expose] public section

namespace QatlibQuantumCircuits.Hopps25

open BinaryCircuit CnotHoles23

variable {V H : Type*} [Fintype V] [DecidableEq V]

instance supportedDec (G : SimpleGraph V) [DecidableRel G.Adj] (b : Mask V) :
    Decidable (Supported G b) := by unfold Supported; infer_instance

instance cardsDec (s : Bool) (b : Mask V) : Decidable (Cards s b) := by
  cases s <;> simp only [Cards,AtLeast,AtMost,Matching,Hits,Bool.false_eq_true,ite_true,ite_false]
    <;> infer_instance

instance transitionDec (b : Mask V) (A B : Mat V) : Decidable (Transition b A B) := by
  unfold Transition Toggles Frame
  letI : ∀ i, Decidable (∀ j, B i j = A i j) := fun i => Fintype.decidableForallFintype (p := fun j => B i j = A i j)
  letI : Decidable (∀ i, (∀ e, b e = true → i ≠ e.2) → ∀ j, B i j = A i j) :=
    Fintype.decidableForallFintype (p := fun i => (∀ e, b e = true → i ≠ e.2) → ∀ j, B i j = A i j)
  infer_instance

instance validDec (G : SimpleGraph V) [DecidableRel G.Adj] (s : Bool) (B A : Mat V)
    (ts : Assignment V) : Decidable (Valid G s B A ts) :=
  match ts with
  | [] => inferInstanceAs (Decidable (A = B))
  | (b,M)::ts =>
    letI := validDec G s B M ts
    inferInstanceAs (Decidable (Supported G b ∧ Cards s b ∧ Transition b A M ∧ Valid G s B M ts))

instance seenDec (A : Mat V) (ts : Assignment V) (r : Bits V) : Decidable (Seen A ts r) := by
  unfold Seen
  letI : ∀ M : Mat V, Decidable (∃ i, M i = r) := fun M => by
    letI : DecidablePred (fun i => M i = r) := fun i => inferInstanceAs (Decidable ((M i : V → F) = r))
    exact Fintype.decidableExistsFintype
  infer_instance

instance modelDec (J : Job V H) [DecidableRel J.graph.Adj] (s : Bool) (ts : Assignment V) :
    Decidable (Model J s ts) := by unfold Model; infer_instance

def checkBits (J : Job V H) [DecidableRel J.graph.Adj] (s : Bool) (ts : Assignment V) : Bool :=
  decide (Model J s ts)

theorem checkBits_iff (J : Job V H) [DecidableRel J.graph.Adj] (s : Bool) (ts : Assignment V) :
    checkBits J s ts = true ↔ Model J s ts := decide_eq_true_iff

def canDepth (J : Job V H) [DecidableRel J.graph.Adj] (K c : ℕ) : Bool :=
  decide (∃ f : Fin K → Cell V, checkBits J false (List.ofFn f) = true ∧ count (List.ofFn f) ≤ c)

theorem canDepth_iff (J : Job V H) [DecidableRel J.graph.Adj] (K c : ℕ) :
    canDepth J K c = true ↔ ByDepth J K c := by
  simp only [canDepth,decide_eq_true_eq,checkBits_iff]
  constructor
  · rintro ⟨f,h,hc⟩
    exact ⟨_,h,List.length_ofFn,hc⟩
  · rintro ⟨ts,h,rfl,hc⟩
    exact ⟨ts.get,by rw [List.ofFn_get]; exact ⟨h,hc⟩⟩

end QatlibQuantumCircuits.Hopps25
