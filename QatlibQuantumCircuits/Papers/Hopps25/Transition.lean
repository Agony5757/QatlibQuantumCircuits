module

public import QatlibQuantumCircuits.Papers.Hopps25.Cardinalities

/-!
# The two XOR implications and the frame condition

The frame rule used for synthesis covers every row which is not a target.
The printed incidence rule is kept separately for checking Eq. (10).
-/

@[expose] public section

namespace QatlibQuantumCircuits.Hopps25

open BinaryCircuit CnotHoles23 Matrix

variable {V : Type*}

def Toggles (b : Mask V) (A B : Mat V) : Prop :=
  ∀ e, b e = true → ∀ j,
    (A e.1 j = 1 → B e.2 j ≠ A e.2 j) ∧ (A e.1 j = 0 → B e.2 j = A e.2 j)

def Idle (b : Mask V) (A B : Mat V) : Prop :=
  ∀ i, (∀ e, b e = true → ¬ Hits i e) → ∀ j, B i j = A i j

def Frame (b : Mask V) (A B : Mat V) : Prop :=
  ∀ i, (∀ e, b e = true → i ≠ e.2) → ∀ j, B i j = A i j

def Transition (b : Mask V) (A B : Mat V) := Toggles b A B ∧ Frame b A B

theorem Frame.idle {b : Mask V} {A B : Mat V} (h : Frame b A B) : Idle b A B :=
  fun i hi => h i (fun e he heq => hi e he (Or.inr heq))

theorem xor_iff (a x y : F) :
    ((a = 1 → y ≠ x) ∧ (a = 0 → y = x)) ↔ y = x + a := by
  revert a x y
  decide

theorem toggles_iff (b : Mask V) (A B : Mat V) :
    Toggles b A B ↔ ∀ e, b e = true → B e.2 = A e.2 + A e.1 := by
  simp only [Toggles,xor_iff,funext_iff,Pi.add_apply]

variable {b : Mask V} {gs : List (Cnot V)} {A B : Mat V} [Fintype V] [DecidableEq V]

theorem Represents.transition (hb : Represents b gs) (hc : Clean gs) :
    Transition b A B ↔ B = circuitParity gs * A := by
  rw [Transition,toggles_iff]
  constructor
  · rintro ⟨ht,hf⟩
    apply Matrix.ext
    intro i j
    by_cases hu : ∀ g ∈ gs, i ≠ g.target
    · rw [fixed_row A hu]
      apply hf
      intro e he
      obtain ⟨g,hg,rfl⟩ := hb.gate he
      exact hu g hg
    · push Not at hu
      obtain ⟨g,hg,rfl⟩ := hu
      rw [hc.target A hg]
      exact congrFun (ht _ (hb.on hg)) j
  · rintro rfl
    constructor
    · intro e he
      obtain ⟨g,hg,rfl⟩ := hb.gate he
      exact hc.target A hg
    · exact fun i hi j => congrFun (fixed_row A (fun g hg => hi _ (hb.on hg))) j

omit [Fintype V] [DecidableEq V] in
theorem serial_iff (G : SimpleGraph V) : SerialStep G b A B ↔
    Supported G b ∧ Cards true b ∧ Transition b A B := by
  constructor
  · rintro ⟨e,he,ha,hu,h1,h0,hf⟩
    refine ⟨fun f h => by rw [hu f h]; exact ha,
      ⟨⟨e,he⟩,?_⟩,fun f h j => ?_,fun i hi => hf i (hi e he)⟩
    · exact fun f k h l => (hu f h).trans (hu k l).symm
    · rw [hu f h]
      exact ⟨h1 j,h0 j⟩
  · rintro ⟨hd,⟨⟨e,he⟩,hu⟩,ht,hf⟩
    have h : AtMost b := hu
    exact ⟨e,he,hd e he,fun f hf => h f e hf he,fun j => (ht e he j).1,
      fun j => (ht e he j).2, fun i hi => hf i (fun f h' => by rw [h f e h' he]; exact hi)⟩

end QatlibQuantumCircuits.Hopps25
