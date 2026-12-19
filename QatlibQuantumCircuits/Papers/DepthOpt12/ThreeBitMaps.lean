module

public import QatlibQuantumCircuits.Papers.DepthOpt12.Toffoli

/-!
# Three-bit reversible gates of Figure 7

Each claim includes all input columns and every output row. In particular
the phases on the four classical reversible maps are all exactly one.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DepthOpt12.Figures

open Check Hardware Qatlib.Foundations.PureStateMath

def negative (x : Reg 3) := ![x 0,x 1,x 2 ^^ ((!x 0) && x 1)]
def quantumOr (x : Reg 3) := ![x 0,x 1,x 2 ^^ (x 0 || x 1)]
def peres (x : Reg 3) := ![x 0,x 1 ^^ x 0,x 2 ^^ (x 0 && x 1)]
def fredkin (x : Reg 3) := if x 0 then ![x 0,x 2,x 1] else x

theorem negative_action : classicalMap fig7b total negative :=
  check_classical (by decide +kernel)

theorem or_action : classicalMap fig7c total quantumOr :=
  check_classical (by decide +kernel)

theorem peres_action : classicalMap fig7d total peres :=
  check_classical (by decide +kernel)

theorem fredkin_action : classicalMap fig7e total fredkin :=
  check_classical (by decide +kernel)

end QatlibQuantumCircuits.DepthOpt12.Figures
