module

public import QatlibQuantumCircuits.Papers.DepthOpt12.Diagram

/-!
# Two-wire diagrams in Figures 4–6 and 12

Amy et al., arXiv:1206.0758v3. Wires are numbered from the top starting
at zero. Layers are listed in matrix order, so time runs from the end of
each list to the beginning. An equal wire trace links the two schedules.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DepthOpt12.Figures

open Hardware

/-- Figure 4a. Two schedules of one physical word. -/
def fig4a : Diagram 2 where
  ordinary :=
    [[cx 0 1 (by decide)]]
  phases :=
    [[cx 0 1 (by decide)]]

theorem fig4a_checked : fig4a.Verified 1 0 ⟨0,0,1,0⟩ :=
  Diagram.verify (by decide)

/-- Figure 4b. Two schedules of one physical word. -/
def fig4b : Diagram 2 where
  ordinary :=
    [[⟨1,.p⟩], [cx 0 1 (by decide)], [⟨1,.pd⟩]]
  phases :=
    [[⟨1,.p⟩], [cx 0 1 (by decide)], [⟨1,.pd⟩]]

theorem fig4b_checked : fig4b.Verified 3 0 ⟨0,2,1,0⟩ :=
  Diagram.verify (by decide)

/-- Figure 4c. Two schedules of one physical word. -/
def fig4c : Diagram 2 where
  ordinary :=
    [[⟨1,.h⟩], [cx 0 1 (by decide)], [⟨1,.h⟩]]
  phases :=
    [[⟨1,.h⟩], [cx 0 1 (by decide)], [⟨1,.h⟩]]

theorem fig4c_checked : fig4c.Verified 3 0 ⟨2,0,1,0⟩ :=
  Diagram.verify (by decide)

/-- Figure 5a. Two schedules of one physical word. -/
def fig5a : Diagram 2 where
  ordinary :=
    [[⟨1,.pd⟩], [⟨1,.h⟩], [⟨1,.td⟩], [cx 0 1 (by decide)], [⟨1,.t⟩], [⟨1,.h⟩], [⟨1,.p⟩]]
  phases :=
    [[⟨1,.pd⟩], [⟨1,.h⟩], [⟨1,.td⟩], [cx 0 1 (by decide)], [⟨1,.t⟩], [⟨1,.h⟩], [⟨1,.p⟩]]

theorem fig5a_checked : fig5a.Verified 7 2 ⟨2,2,1,2⟩ :=
  Diagram.verify (by decide)

/-- Figure 5b. Two schedules of one physical word. -/
def fig5b : Diagram 2 where
  ordinary :=
    [[⟨0,.t⟩, ⟨1,.t⟩], [cx 1 0 (by decide)], [⟨0,.td⟩], [cx 1 0 (by decide)]]
  phases :=
    [[⟨0,.t⟩, ⟨1,.t⟩], [cx 1 0 (by decide)], [⟨0,.td⟩], [cx 1 0 (by decide)]]

theorem fig5b_checked : fig5b.Verified 4 2 ⟨0,0,2,3⟩ :=
  Diagram.verify (by decide)

/-- Figure 5c. Two schedules of one physical word. -/
def fig5c : Diagram 2 where
  ordinary :=
    [[⟨1,.h⟩], [cx 1 0 (by decide)], [⟨0,.td⟩, ⟨1,.t⟩], [cx 1 0 (by decide)],
    [⟨0,.t⟩, ⟨1,.h⟩]]
  phases :=
    [[⟨1,.h⟩], [cx 1 0 (by decide)], [⟨0,.td⟩, ⟨1,.t⟩], [cx 1 0 (by decide)],
    [⟨0,.t⟩, ⟨1,.h⟩]]

theorem fig5c_checked : fig5c.Verified 5 2 ⟨2,0,2,3⟩ :=
  Diagram.verify (by decide)

/-- Figure 6. Two schedules of one physical word. -/
def fig6 : Diagram 2 where
  ordinary :=
    [[⟨1,.pd⟩], [cx 0 1 (by decide)], [⟨0,.h⟩], [cx 0 1 (by decide)], [⟨0,.t⟩, ⟨1,.td⟩],
    [cx 0 1 (by decide)], [⟨0,.h⟩], [⟨0,.p⟩, ⟨1,.p⟩], [cx 0 1 (by decide)]]
  phases :=
    [[⟨1,.pd⟩], [cx 0 1 (by decide)], [⟨0,.h⟩], [cx 0 1 (by decide)], [⟨0,.t⟩, ⟨1,.td⟩],
    [cx 0 1 (by decide)], [⟨0,.h⟩], [⟨0,.p⟩, ⟨1,.p⟩], [cx 0 1 (by decide)]]

theorem fig6_checked : fig6.Verified 9 1 ⟨2,3,4,2⟩ :=
  Diagram.verify (by decide)

/-- Figure 12. Two schedules of one physical word. -/
def fig12 : Diagram 2 where
  ordinary :=
    [[⟨0,.h⟩, ⟨1,.p⟩], [cx 1 0 (by decide)], [cx 0 1 (by decide)], [⟨0,.h⟩, ⟨1,.h⟩],
    [⟨0,.t⟩, ⟨1,.t⟩], [cx 1 0 (by decide)], [⟨1,.h⟩], [⟨1,.p⟩], [⟨1,.h⟩]]
  phases :=
    [[⟨0,.h⟩, ⟨1,.p⟩], [cx 1 0 (by decide)], [cx 0 1 (by decide)], [⟨0,.h⟩, ⟨1,.h⟩],
    [⟨0,.t⟩, ⟨1,.t⟩], [cx 1 0 (by decide)], [⟨1,.h⟩], [⟨1,.p⟩], [⟨1,.h⟩]]

theorem fig12_checked : fig12.Verified 9 1 ⟨5,2,3,2⟩ :=
  Diagram.verify (by decide)

end QatlibQuantumCircuits.DepthOpt12.Figures
