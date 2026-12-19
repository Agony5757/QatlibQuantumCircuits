module

public import QatlibQuantumCircuits.Papers.CnotHoles23.WorkedPlugging
public import QatlibQuantumCircuits.Papers.CnotHoles23.Composition

/-!
# Empty successors and logical row numbers

The first use of a successor need not exist. The worked example also
distinguishes a logical position from the temporal label stored there.
-/

@[expose] public section

namespace QatlibQuantumCircuits.CnotHoles23

variable {V H : Type*} [DecidableEq V] [DecidableEq H]

theorem terminal_hole (i : V) (h : H) :
    let w : Word V H := [.hole i h]
    (opened w).gates = [] ∧ h ∈ (opened w).pending ∧
      (opened w).source h = Sum.inl i ∧ (opened w).dest h = Sum.inr h ∧
      Process (opened w) [h] (view w ∅) := by
  intro w
  have hw : Once w := by simp [Once,w,names,cuts]
  refine ⟨rfl,by simp [opened,w,names,cuts],?_,rfl,(compose_all hw _ (.refl _)).1⟩
  change saved (advance 1 i h) h = _
  rw [saved_advance,ite_eq_left rfl];rfl

namespace Example

/-- At the first pivot the row is in logical position one and has temporal
label five, outside the domain of the logical endpoint map. -/
theorem first_position :
    live (finish 1 original) 1 = label 5 ∧
    (∀ j : L, live (finish 1 original) j = label 5 → j=1) ∧
    ¬∃ j : L, Sum.inl j = label 5 := by decide +kernel

/-- The temporal input following H has no CNOT successor in equation (3). -/
theorem last_successor_idle :
    (opened original).dest 1 = label 5 ∧
    Absent (label 5) (opened original).gates := by
  refine ⟨rfl,?_⟩
  simp [opened,original,temporal,Absent,skips]
  repeat' first | apply And.intro | decide +kernel

end Example
end QatlibQuantumCircuits.CnotHoles23
