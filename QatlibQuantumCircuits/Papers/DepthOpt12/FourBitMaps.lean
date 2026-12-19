module

public import QatlibQuantumCircuits.Papers.DepthOpt12.Toffoli
public import QatlibQuantumCircuits.Papers.DepthOpt12.FourDiagrams

/-!
# Four-wire examples in Figures 9, 11 and 15

The two implementations in Figure 9 agree on all eight clean columns. The
adder is checked on all sixteen columns, including arbitrary input carry
storage. The one extra Toffoli wire is restored with no phase error.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DepthOpt12.Figures

open Check Hardware Qatlib.Foundations.PureStateMath ExactCT14

def cleanFourth (x : Reg 4) := !x 3

/-- The sum and carry in the reversible convention of Figure 11. -/
def adder (x : Reg 4) : Reg 4 :=
  ![x 0, x 0 ^^ x 1, x 0 ^^ x 1 ^^ x 2,
    x 3 ^^ (x 0 && x 1) ^^ ((x 0 ^^ x 1) && x 2)]

theorem adder_action : classicalMap fig11 total adder :=
  check_classical (by decide +kernel)

def toffoliWithBit (x : Reg 4) := Function.update x 2 (x 2 ^^ (x 0 && x 1))

theorem toffoli_two_stages : classicalMap fig15 cleanFourth toffoliWithBit :=
  check_classical (by decide +kernel)

private theorem example_check :
    allBits 4 (fun x => x 3 || allBits 4 (fun y =>
      same (eval fig9a.word (column x) y) (eval fig9b.word (column x) y))) := by
  decide +kernel

/-- Figure 9 trades a clean fourth wire for one fewer layer. This checks the
actions and the displayed schedules, independently of any global lower bound. -/
theorem six_instead_of_seven (x y : Reg 4) (h : x 3 = false) :
    matrix fig9a y x = matrix fig9b y x := by
  have hg := (allBits_iff _ _).mp example_check x
  rw [h,Bool.false_or] at hg
  have e := congrArg Coeff.val (same_eq ((allBits_iff _ _).mp hg y))
  have he : hcount fig9a.word = hcount fig9b.word := by decide +kernel
  rw [coefficient,coefficient,he] at e
  exact mul_left_cancel₀ (pow_ne_zero _ rTwo_ne) e

end QatlibQuantumCircuits.DepthOpt12.Figures
