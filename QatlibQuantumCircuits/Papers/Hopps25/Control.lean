module

public import QatlibQuantumCircuits.Papers.Hopps25.Correspondence

/-!
# A two-wire false positive with the printed frame condition

Even using conjunction for every outer index, the active control in
Eq. (10) is unconstrained. The false endpoint is itself reversible.
-/

@[expose] public section

namespace QatlibQuantumCircuits.Hopps25.Control

open BinaryCircuit Matrix CnotHoles23

abbrev Q := Fin 2

def a : Cnot Q := ⟨0,1,by decide⟩
def b : Cnot Q := ⟨1,0,by decide⟩
def mask : Mask Q := encodeLayer [a]
def sum : Bits Q := fun _ => 1
def wrong : Mat Q := Matrix.of fun i j => if i = 0 then (1 : Mat Q) 1 j else 1

def task : Job Q Unit := ⟨⊤,1,wrong,[((),sum)]⟩

theorem wrong_one : wrong 1 = sum := by funext j; rfl

theorem modified (i : Q) : wrong i ≠ (1 : Mat Q) i := by
  have h : ∀ j : Q, wrong j 0 ≠ (1 : Mat Q) j 0 := by decide +kernel
  exact fun e => h i (congrFun e 0)

theorem reversible : circuitParity [a,b] = wrong := by
  rw [show [a,b] = [a] ++ [b] from rfl,circuitParity_append,
    show circuitParity [a] = a.parity by simp [circuitParity],
    show circuitParity [b] = b.parity by simp [circuitParity]]
  have ha : a.parity = updateRow (1 : Mat Q) 1 ((1 : Mat Q) 1 + (1 : Mat Q) 0) :=
    (mul_one a.parity).symm.trans (a.parity_mul _)
  rw [b.parity_mul,ha]
  apply Matrix.ext
  simp only [Fin.forall_fin_two]
  decide +kernel

theorem raw :
    Supported (⊤ : SimpleGraph Q) mask ∧ Cards true mask ∧ Cards false mask ∧
    Toggles mask 1 wrong ∧ Idle mask 1 wrong ∧
    (∀ p ∈ task.terms, Seen 1 [(mask,wrong)] p.2) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro e he
    have h : e = (0,1) := by simpa [mask,encodeLayer,a,ends] using he
    rw [h]
    exact a.distinct
  · unfold Cards AtLeast
    simp only [ite_true]
    unfold AtMost
    decide +kernel
  · unfold Cards AtLeast
    simp only [Bool.false_eq_true,ite_false]
    unfold Matching Hits
    decide +kernel
  · unfold Toggles
    decide +kernel
  · unfold Idle Hits
    simp only [Fin.forall_fin_two]
    decide +kernel
  · intro p hp
    have he : p = ((),sum) := by simpa [task] using hp
    subst p
    exact ⟨wrong,by simp,1,wrong_one⟩

theorem excluded : ¬ Frame mask 1 wrong := by
  unfold Frame
  simp only [Fin.forall_fin_two]
  decide +kernel

theorem no_single (g : Cnot Q) : circuitParity [g] * (1 : Mat Q) ≠ wrong := by
  intro h
  apply modified g.control
  rw [← h]
  exact fixed_row _ (by simpa using g.distinct)

theorem exact_two : task.Accepts [a,b] ∧
    ∀ gs, task.Accepts gs → 2 ≤ gs.length := by
  constructor
  · have he : circuitParity [a,b] * (1 : Mat Q) = wrong := by rw [reversible,mul_one]
    refine ⟨fun g _ => g.distinct,he,?_⟩
    intro p hp
    have h : p = ((),sum) := by simpa [task] using hp
    subst p
    exact ⟨[a,b],[],1,rfl,by change (_ * (1 : Mat Q)) 1 = sum; rw [he,wrong_one]⟩
  · intro gs h
    have he : circuitParity gs * (1 : Mat Q) = wrong := h.2.1
    match gs with
    | [] =>
      exact False.elim (modified 0 (by rw [← he]; simp [circuitParity]))
    | [g] => exact False.elim (no_single g he)
    | _ :: _ :: _ => simp

end QatlibQuantumCircuits.Hopps25.Control
