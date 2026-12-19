module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Order.Field.Rat

/-!
# Recomputing Table 3 from the printed rows

The reduction is a percentage. Error and time in seconds are integers
in ten-thousandths. Averages below give equal weight to each included
row, without estimating missing trials or a 14-wire column.
-/

@[expose] public section

namespace QatlibQuantumCircuits.ApproxDiag24.Bench

structure Row where
  percent : ℕ
  value : ℕ
  time : ℕ
  deriving DecidableEq

def eight : List Row :=
  [⟨50,2677,359⟩,⟨45,2288,337⟩,⟨40,1923,331⟩,⟨35,1572,308⟩,⟨30,1266,314⟩,
   ⟨25,986,290⟩,⟨20,749,304⟩,⟨15,526,275⟩,⟨10,348,293⟩,⟨5,217,286⟩]

def ten : List Row :=
  [⟨50,2560,4879⟩,⟨45,2192,4282⟩,⟨40,1842,3984⟩,⟨35,1524,3804⟩,⟨30,1199,3787⟩,
   ⟨25,934,3696⟩,⟨20,686,3819⟩,⟨15,475,3909⟩,⟨10,316,3925⟩,⟨5,179,3871⟩]

def twelve : List Row :=
  [⟨50,2508,83920⟩,⟨45,2154,72275⟩,⟨40,1810,70614⟩,⟨35,1468,66568⟩,⟨30,1167,66093⟩,
   ⟨25,907,64527⟩,⟨20,661,64664⟩,⟨15,458,66140⟩,⟨10,284,66088⟩,⟨5,154,66715⟩]

def fifteen : List Row :=
  [⟨50,2470,8401679⟩,⟨45,2106,6270197⟩,⟨40,1763,6420624⟩,⟨35,1437,5841792⟩,
   ⟨30,1146,5807165⟩,⟨25,878,5529863⟩,⟨20,642,5504549⟩,⟨15,437,5640758⟩,
   ⟨10,263,5575657⟩,⟨5,130,5644382⟩]

def within (xs : List Row) := xs.filter fun r => 0 < r.value && r.value ≤ 1200

def allRows := eight ++ ten ++ twelve ++ fifteen

def ratio (r : Row) : ℚ := 100 * r.percent / r.value

def avg (f : Row → ℚ) (xs : List Row) : ℚ :=
  ((within xs).map f).sum / (within xs).length

def time (xs : List Row) : ℚ := avg (fun r => r.time) xs / 10000

def decreases (xs ys : List Row) : Prop := xs.length = ys.length ∧
  ∀ p ∈ xs.zip ys, p.1.percent = p.2.percent ∧ p.2.value < p.1.value

theorem width : allRows.length = 40 ∧ decreases eight ten ∧ decreases ten twelve ∧
    decreases twelve fifteen := by unfold decreases; decide +kernel

theorem example_fifteen :
    fifteen[4]? = some ⟨30,1146,5807165⟩ ∧ fifteen[5]? = some ⟨25,878,5529863⟩ ∧
    (∀ r ∈ fifteen, r.percent = 30 → r.value ≠ 878) ∧
    fifteen[7]? = some ⟨15,437,5640758⟩ ∧ fifteen[9]? = some ⟨5,130,5644382⟩ := by decide +kernel

theorem ratios :
    (within allRows).length = 23 ∧
    (∀ r ∈ within allRows, 500/217 ≤ ratio r ∧ ratio r ≤ 50/13) ∧
    (∃ r ∈ within allRows, ratio r = 500/217) ∧ (∃ r ∈ within allRows, ratio r = 50/13) ∧
    2978/1000 < avg ratio allRows ∧ avg ratio allRows < 2979/1000 := by decide +kernel

theorem twelve_endpoint :
    ∀ r ∈ twelve, r.percent = 5 → ratio r = 250/77 ∧ ratio r < 13/4 := by decide +kernel

theorem means :
    time eight = 1448/50000 ∧ time ten = 23007/60000 ∧
    time twelve = 394227/60000 ∧ time fifteen = 33702374/60000 := by decide +kernel

theorem rounded :
    |time eight - 3/100| < 1/200 ∧ |time ten - 38/100| < 1/200 ∧
    |time twelve - 657/100| < 1/200 ∧ |time fifteen - 56171/100| < 1/200 := by decide +kernel

end QatlibQuantumCircuits.ApproxDiag24.Bench
