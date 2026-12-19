module

public import QatlibQuantumCircuits.Papers.DepthOpt12.Diagram

/-!
# Three-wire diagrams in Figures 7, 8, 10 and 13

Amy et al., arXiv:1206.0758v3. Wires are numbered from the top starting
at zero. Layers are listed in matrix order, so time runs from the end of
each list to the beginning. An equal wire trace links the two schedules.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DepthOpt12.Figures

open Hardware

/-- Figure 7a. Two schedules of one physical word. -/
def fig7a : Diagram 3 where
  ordinary :=
    [[cx 1 0 (by decide), ⟨2,.h⟩], [⟨0,.t⟩, ⟨2,.td⟩], [cx 2 0 (by decide)],
    [⟨0,.td⟩, cx 1 2 (by decide)], [cx 1 0 (by decide), ⟨2,.t⟩],
    [⟨0,.t⟩, cx 1 2 (by decide)], [cx 2 0 (by decide)], [⟨0,.td⟩, ⟨1,.td⟩, ⟨2,.h⟩]]
  phases :=
    [[⟨2,.h⟩], [cx 1 0 (by decide)], [⟨0,.t⟩, ⟨2,.td⟩], [cx 2 0 (by decide)], [⟨0,.td⟩],
    [cx 1 2 (by decide)], [cx 1 0 (by decide)], [⟨0,.t⟩, ⟨2,.t⟩], [cx 1 2 (by decide)],
    [cx 2 0 (by decide)], [⟨0,.td⟩, ⟨1,.td⟩], [⟨2,.h⟩]]

theorem fig7a_checked : fig7a.Verified 8 4 ⟨2,0,6,7⟩ :=
  Diagram.verify (by decide)

/-- Figure 7b. Two schedules of one physical word. -/
def fig7b : Diagram 3 where
  ordinary :=
    [[cx 1 0 (by decide), ⟨2,.h⟩], [⟨0,.td⟩, cx 2 1 (by decide)],
    [⟨1,.t⟩, cx 2 0 (by decide)], [⟨0,.t⟩, cx 2 1 (by decide)], [cx 1 0 (by decide)],
    [⟨0,.td⟩, ⟨2,.td⟩], [cx 2 0 (by decide)], [⟨0,.t⟩, ⟨2,.h⟩, ⟨1,.td⟩]]
  phases :=
    [[cx 1 0 (by decide)], [⟨0,.td⟩], [⟨2,.h⟩], [cx 2 1 (by decide)], [cx 2 0 (by decide)],
    [⟨0,.t⟩, ⟨1,.t⟩], [cx 2 1 (by decide)], [cx 1 0 (by decide)], [⟨0,.td⟩, ⟨2,.td⟩],
    [cx 2 0 (by decide)], [⟨0,.t⟩, ⟨1,.td⟩], [⟨2,.h⟩]]

theorem fig7b_checked : fig7b.Verified 8 4 ⟨2,0,6,7⟩ :=
  Diagram.verify (by decide)

/-- Figure 7c. Two schedules of one physical word. -/
def fig7c : Diagram 3 where
  ordinary :=
    [[cx 0 1 (by decide), ⟨2,.h⟩], [⟨1,.td⟩, cx 2 0 (by decide)],
    [⟨0,.t⟩, cx 2 1 (by decide)], [cx 2 0 (by decide), ⟨1,.t⟩],
    [cx 0 1 (by decide), ⟨2,.pd⟩], [⟨1,.t⟩, ⟨2,.td⟩], [cx 2 1 (by decide)],
    [⟨1,.td⟩, ⟨2,.h⟩, ⟨0,.td⟩]]
  phases :=
    [[cx 0 1 (by decide)], [⟨1,.td⟩], [⟨2,.h⟩], [cx 2 0 (by decide)], [cx 2 1 (by decide)],
    [⟨1,.t⟩, ⟨0,.t⟩], [cx 2 0 (by decide)], [⟨2,.pd⟩], [cx 0 1 (by decide)],
    [⟨1,.t⟩, ⟨2,.td⟩], [cx 2 1 (by decide)], [⟨1,.td⟩, ⟨0,.td⟩], [⟨2,.h⟩]]

theorem fig7c_checked : fig7c.Verified 8 4 ⟨2,1,6,7⟩ :=
  Diagram.verify (by decide)

/-- Figure 7d. Two schedules of one physical word. -/
def fig7d : Diagram 3 where
  ordinary :=
    [[⟨1,.td⟩, ⟨2,.h⟩], [cx 2 1 (by decide)], [⟨2,.t⟩], [cx 0 2 (by decide), ⟨1,.t⟩],
    [cx 0 1 (by decide), ⟨2,.td⟩], [⟨1,.td⟩, cx 0 2 (by decide)], [cx 2 1 (by decide)],
    [⟨0,.t⟩, ⟨1,.t⟩, ⟨2,.h⟩]]
  phases :=
    [[⟨1,.td⟩], [⟨2,.h⟩], [cx 2 1 (by decide)], [⟨1,.t⟩, ⟨2,.t⟩], [cx 0 2 (by decide)],
    [cx 0 1 (by decide)], [⟨1,.td⟩, ⟨2,.td⟩], [cx 0 2 (by decide)], [cx 2 1 (by decide)],
    [⟨0,.t⟩, ⟨1,.t⟩], [⟨2,.h⟩]]

theorem fig7d_checked : fig7d.Verified 8 4 ⟨2,0,5,7⟩ :=
  Diagram.verify (by decide)

/-- Figure 7e. Two schedules of one physical word. -/
def fig7e : Diagram 3 where
  ordinary :=
    [[cx 2 1 (by decide)], [⟨1,.t⟩, ⟨2,.h⟩], [cx 2 1 (by decide)],
    [⟨1,.td⟩, cx 0 2 (by decide)], [cx 0 1 (by decide), ⟨2,.td⟩],
    [cx 0 2 (by decide), ⟨1,.t⟩], [cx 2 1 (by decide)], [⟨0,.t⟩, ⟨1,.td⟩, ⟨2,.t⟩],
    [cx 0 1 (by decide), ⟨2,.h⟩], [cx 2 1 (by decide)]]
  phases :=
    [[cx 2 1 (by decide)], [⟨1,.t⟩], [⟨2,.h⟩], [cx 2 1 (by decide)], [⟨1,.td⟩],
    [cx 0 2 (by decide)], [cx 0 1 (by decide)], [⟨1,.t⟩, ⟨2,.td⟩], [cx 0 2 (by decide)],
    [cx 2 1 (by decide)], [⟨0,.t⟩, ⟨1,.td⟩, ⟨2,.t⟩], [⟨2,.h⟩], [cx 0 1 (by decide)],
    [cx 2 1 (by decide)]]

theorem fig7e_checked : fig7e.Verified 10 4 ⟨2,0,8,7⟩ :=
  Diagram.verify (by decide)

/-- Figure 8a. Two schedules of one physical word. -/
def fig8a : Diagram 3 where
  ordinary :=
    [[cx 0 2 (by decide)], [cx 1 2 (by decide)], [⟨1,.t⟩, ⟨2,.td⟩],
    [cx 1 2 (by decide), ⟨0,.t⟩], [cx 0 2 (by decide)]]
  phases :=
    [[cx 0 2 (by decide)], [cx 1 2 (by decide)], [⟨0,.t⟩, ⟨1,.t⟩, ⟨2,.td⟩],
    [cx 1 2 (by decide)], [cx 0 2 (by decide)]]

theorem fig8a_checked : fig8a.Verified 5 1 ⟨0,0,4,3⟩ :=
  Diagram.verify (by decide)

/-- Figure 8b. Two schedules of one physical word. -/
def fig8b : Diagram 3 where
  ordinary :=
    [[cx 0 2 (by decide), ⟨1,.h⟩], [cx 1 2 (by decide)], [⟨1,.t⟩, ⟨2,.td⟩],
    [cx 1 2 (by decide), ⟨0,.t⟩], [⟨1,.h⟩, cx 0 2 (by decide)]]
  phases :=
    [[⟨1,.h⟩], [cx 0 2 (by decide)], [cx 1 2 (by decide)], [⟨0,.t⟩, ⟨1,.t⟩, ⟨2,.td⟩],
    [cx 1 2 (by decide)], [cx 0 2 (by decide)], [⟨1,.h⟩]]

theorem fig8b_checked : fig8b.Verified 5 1 ⟨2,0,4,3⟩ :=
  Diagram.verify (by decide)

/-- Figure 10. Two schedules of one physical word. -/
def fig10 : Diagram 3 where
  ordinary :=
    [[cx 0 1 (by decide), ⟨2,.h⟩], [⟨0,.p⟩, cx 1 2 (by decide)], [cx 2 0 (by decide)],
    [⟨0,.td⟩], [cx 1 0 (by decide), ⟨2,.t⟩], [cx 1 2 (by decide)], [⟨0,.td⟩, ⟨2,.t⟩],
    [cx 0 2 (by decide)], [⟨0,.h⟩], [⟨0,.t⟩], [⟨0,.h⟩], [cx 0 2 (by decide)], [⟨2,.td⟩],
    [cx 1 2 (by decide), ⟨0,.t⟩], [cx 1 0 (by decide)], [⟨0,.t⟩, ⟨2,.td⟩],
    [cx 2 0 (by decide)], [⟨0,.pd⟩, cx 1 2 (by decide)], [cx 0 1 (by decide), ⟨2,.h⟩]]
  phases :=
    [[⟨2,.h⟩], [cx 0 1 (by decide)], [cx 1 2 (by decide)], [⟨0,.p⟩], [cx 2 0 (by decide)],
    [⟨2,.t⟩, ⟨0,.td⟩], [cx 1 0 (by decide)], [cx 1 2 (by decide)], [⟨0,.td⟩, ⟨2,.t⟩],
    [cx 0 2 (by decide)], [⟨0,.h⟩], [⟨0,.t⟩], [⟨0,.h⟩], [cx 0 2 (by decide)],
    [⟨0,.t⟩, ⟨2,.td⟩], [cx 1 2 (by decide)], [cx 1 0 (by decide)], [⟨0,.t⟩, ⟨2,.td⟩],
    [cx 2 0 (by decide)], [cx 1 2 (by decide)], [⟨0,.pd⟩], [⟨2,.h⟩], [cx 0 1 (by decide)]]

theorem fig10_checked : fig10.Verified 19 5 ⟨4,2,12,9⟩ :=
  Diagram.verify (by decide)

/-- Figure 13. Two schedules of one physical word. -/
def fig13 : Diagram 3 where
  ordinary :=
    [[cx 1 0 (by decide), ⟨2,.h⟩], [cx 0 2 (by decide)], [cx 2 1 (by decide)],
    [⟨0,.td⟩, ⟨1,.td⟩], [cx 0 1 (by decide), ⟨2,.t⟩], [cx 0 2 (by decide), ⟨1,.td⟩],
    [cx 2 1 (by decide)], [⟨2,.t⟩, cx 1 0 (by decide)], [⟨2,.h⟩, ⟨0,.t⟩, ⟨1,.t⟩]]
  phases :=
    [[⟨2,.h⟩], [cx 1 0 (by decide)], [cx 0 2 (by decide)], [cx 2 1 (by decide)],
    [⟨0,.td⟩, ⟨1,.td⟩], [cx 0 1 (by decide)], [⟨1,.td⟩, ⟨2,.t⟩], [cx 0 2 (by decide)],
    [cx 2 1 (by decide)], [cx 1 0 (by decide)], [⟨0,.t⟩, ⟨1,.t⟩, ⟨2,.t⟩], [⟨2,.h⟩]]

theorem fig13_checked : fig13.Verified 9 3 ⟨2,0,7,7⟩ :=
  Diagram.verify (by decide)

end QatlibQuantumCircuits.DepthOpt12.Figures
