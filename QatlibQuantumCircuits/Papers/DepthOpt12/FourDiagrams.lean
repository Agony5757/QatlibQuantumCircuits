module

public import QatlibQuantumCircuits.Papers.DepthOpt12.Diagram

/-!
# Four-wire diagrams in Figures 9, 11, 14 and 15

Amy et al., arXiv:1206.0758v3. Wires are numbered from the top starting
at zero. Layers are listed in matrix order, so time runs from the end of
each list to the beginning. An equal wire trace links the two schedules.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DepthOpt12.Figures

open Hardware

/-- Figure 9a. Two schedules of one physical word. -/
def fig9a : Diagram 4 where
  ordinary :=
    [[cx 0 1 (by decide)], [⟨1,.t⟩], [cx 2 1 (by decide), ⟨0,.t⟩],
    [⟨1,.td⟩, cx 0 2 (by decide)], [cx 0 1 (by decide), ⟨2,.td⟩], [cx 2 0 (by decide)],
    [⟨0,.pd⟩, ⟨2,.h⟩]]
  phases :=
    [[cx 0 1 (by decide)], [⟨0,.t⟩, ⟨1,.t⟩], [cx 2 1 (by decide)], [cx 0 2 (by decide)],
    [⟨2,.td⟩, ⟨1,.td⟩], [cx 0 1 (by decide)], [cx 2 0 (by decide)], [⟨2,.h⟩], [⟨0,.pd⟩]]

theorem fig9a_checked : fig9a.Verified 7 2 ⟨1,1,5,4⟩ :=
  Diagram.verify (by decide)

/-- Figure 9b. Two schedules of one physical word. -/
def fig9b : Diagram 4 where
  ordinary :=
    [[cx 0 1 (by decide), cx 2 3 (by decide)], [cx 1 3 (by decide), cx 0 2 (by decide)],
    [⟨0,.t⟩, ⟨1,.t⟩, ⟨2,.td⟩, ⟨3,.td⟩], [cx 1 3 (by decide), cx 2 0 (by decide)],
    [cx 0 3 (by decide), cx 2 1 (by decide)], [⟨0,.pd⟩, ⟨2,.h⟩]]
  phases :=
    [[cx 0 1 (by decide), cx 2 3 (by decide)], [cx 1 3 (by decide), cx 0 2 (by decide)],
    [⟨0,.t⟩, ⟨1,.t⟩, ⟨2,.td⟩, ⟨3,.td⟩], [cx 1 3 (by decide), cx 2 0 (by decide)],
    [cx 0 3 (by decide), cx 2 1 (by decide)], [⟨0,.pd⟩, ⟨2,.h⟩]]

theorem fig9b_checked : fig9b.Verified 6 1 ⟨1,1,8,4⟩ :=
  Diagram.verify (by decide)

/-- Figure 11. Two schedules of one physical word. -/
def fig11 : Diagram 4 where
  ordinary :=
    [[⟨3,.h⟩], [cx 3 0 (by decide)], [⟨3,.p⟩], [cx 0 1 (by decide), cx 2 3 (by decide)],
    [⟨0,.td⟩, ⟨1,.td⟩, ⟨2,.td⟩, ⟨3,.t⟩], [cx 0 1 (by decide), cx 2 3 (by decide)],
    [cx 3 0 (by decide), cx 1 2 (by decide)], [cx 2 3 (by decide)], [⟨2,.t⟩, ⟨3,.td⟩],
    [cx 2 3 (by decide), cx 0 1 (by decide)], [⟨3,.h⟩, ⟨0,.t⟩, ⟨1,.t⟩]]
  phases :=
    [[⟨3,.h⟩], [cx 3 0 (by decide)], [⟨3,.p⟩], [cx 2 3 (by decide)], [cx 0 1 (by decide)],
    [⟨0,.td⟩, ⟨1,.td⟩, ⟨2,.td⟩, ⟨3,.t⟩], [cx 2 3 (by decide)], [cx 0 1 (by decide)],
    [cx 1 2 (by decide)], [cx 3 0 (by decide)], [cx 2 3 (by decide)],
    [cx 0 1 (by decide)], [⟨0,.t⟩, ⟨1,.t⟩, ⟨2,.t⟩, ⟨3,.td⟩], [cx 2 3 (by decide)],
    [⟨3,.h⟩]]

theorem fig11_checked : fig11.Verified 11 2 ⟨2,1,10,8⟩ :=
  Diagram.verify (by decide)

/-- Figure 14. Two schedules of one physical word. -/
def fig14 : Diagram 4 where
  ordinary :=
    [[⟨0,.p⟩, ⟨2,.h⟩], [cx 0 3 (by decide), cx 2 1 (by decide)],
    [cx 1 3 (by decide), cx 2 0 (by decide)], [⟨0,.td⟩, ⟨1,.td⟩, ⟨2,.t⟩, ⟨3,.t⟩],
    [cx 1 3 (by decide), cx 0 2 (by decide)], [cx 0 1 (by decide)], [⟨0,.h⟩], [⟨0,.t⟩],
    [⟨0,.h⟩, cx 2 3 (by decide)], [cx 0 1 (by decide), cx 2 3 (by decide)],
    [cx 1 3 (by decide), cx 0 2 (by decide)], [⟨0,.t⟩, ⟨1,.t⟩, ⟨2,.td⟩, ⟨3,.td⟩],
    [cx 1 3 (by decide), cx 2 0 (by decide)], [cx 0 3 (by decide), cx 2 1 (by decide)],
    [⟨0,.pd⟩, ⟨2,.h⟩]]
  phases :=
    [[⟨0,.p⟩, ⟨2,.h⟩], [cx 0 3 (by decide), cx 2 1 (by decide)],
    [cx 1 3 (by decide), cx 2 0 (by decide)], [⟨0,.td⟩, ⟨1,.td⟩, ⟨2,.t⟩, ⟨3,.t⟩],
    [cx 1 3 (by decide), cx 0 2 (by decide)], [cx 0 1 (by decide)], [⟨0,.h⟩], [⟨0,.t⟩],
    [⟨0,.h⟩, cx 2 3 (by decide)], [cx 0 1 (by decide), cx 2 3 (by decide)],
    [cx 1 3 (by decide), cx 0 2 (by decide)], [⟨0,.t⟩, ⟨1,.t⟩, ⟨2,.td⟩, ⟨3,.td⟩],
    [cx 1 3 (by decide), cx 2 0 (by decide)], [cx 0 3 (by decide), cx 2 1 (by decide)],
    [⟨0,.pd⟩, ⟨2,.h⟩]]

theorem fig14_checked : fig14.Verified 15 3 ⟨4,2,16,9⟩ :=
  Diagram.verify (by decide)

/-- Figure 15. Two schedules of one physical word. -/
def fig15 : Diagram 4 where
  ordinary :=
    [[cx 1 0 (by decide), ⟨2,.h⟩], [cx 2 1 (by decide)], [cx 0 2 (by decide)],
    [cx 0 3 (by decide)], [cx 1 3 (by decide)], [⟨1,.td⟩, ⟨3,.td⟩],
    [cx 1 3 (by decide), ⟨0,.td⟩], [cx 0 3 (by decide), ⟨2,.t⟩], [cx 0 2 (by decide)],
    [cx 2 1 (by decide)], [⟨2,.t⟩, cx 1 0 (by decide)], [⟨2,.h⟩, ⟨0,.t⟩, ⟨1,.t⟩]]
  phases :=
    [[⟨2,.h⟩], [cx 1 0 (by decide)], [cx 2 1 (by decide)], [cx 0 2 (by decide)],
    [cx 0 3 (by decide)], [cx 1 3 (by decide)], [⟨0,.td⟩, ⟨1,.td⟩, ⟨2,.t⟩, ⟨3,.td⟩],
    [cx 1 3 (by decide)], [cx 0 3 (by decide)], [cx 0 2 (by decide)],
    [cx 2 1 (by decide)], [cx 1 0 (by decide)], [⟨0,.t⟩, ⟨1,.t⟩, ⟨2,.t⟩], [⟨2,.h⟩]]

theorem fig15_checked : fig15.Verified 12 2 ⟨2,0,10,7⟩ :=
  Diagram.verify (by decide)

end QatlibQuantumCircuits.DepthOpt12.Figures
