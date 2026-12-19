module

public import QatlibQuantumCircuits.Papers.DepthOpt12.PauliAndRoot
public import QatlibQuantumCircuits.Papers.DepthOpt12.ThreeDiagrams
public import QatlibQuantumCircuits.Papers.DepthOpt12.FourDiagrams
import Mathlib.Tactic.LinearCombination

/-!
# Clean columns for Figures 8, 10 and 14

The last two wires of Figure 14 must both start in zero for this simulation.
The extra wire relative to Figure 10 supplements an existing work qubit.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DepthOpt12.Figures

open Check Hardware Qatlib.Foundations.PureStateMath ExactCT14 ExactCT14.CT Matrix Complex

def cleanThird (x : Reg 3) := !x 2

def lowPair (x : Reg 3) : Reg 2 := ![x 0,x 1]

def liftedQ (hi : Bool → Bool → Q) (k : ℕ) (x y : Reg 3) : Q :=
  if y 2 then zero else encoded2 (fun i j => scale k (identityQ i j)) hi (lowPair x) (lowPair y)

theorem liftedQ_action (D : Diagram 3) (M : Matrix Bool Bool ℂ)
    (k : ℕ) (hi : Bool → Bool → Q)
    (cert : table D cleanThird k (liftedQ hi k))
    (e : ∀ i j, (hi i j).val / rTwo^k = M i j) (x y : Reg 3) (hx : x 2 = false) :
    matrix D y x = if y 2 then 0 else control M (lowPair y) (lowPair x) := by
  rw [table_sound cert x y (by simp [cleanThird,hx]),liftedQ]
  split
  · simp
  rw [encoded2,control,of_apply]
  split
  · split
    · exact e _ _
    · rw [scale_val,mul_div_cancel_left₀ _ (pow_ne_zero _ rTwo_ne)]
      simp [identityQ,one_apply,apply_ite Coeff.val]
  · simp

theorem fig8a_action (x y : Reg 3) (hx : x 2 = false) :
    matrix fig8a y x = if y 2 then 0 else control S (lowPair y) (lowPair x) := by
  apply liftedQ_action _ _ 0 pQ _ _ _ _ hx
  · decide +kernel
  · intro i j; cases i <;> cases j <;> simp [pQ,identityQ,phase_diagonal]

theorem fig8b_action (x y : Reg 3) (hx : x 2 = false) :
    matrix fig8b y x = if y 2 then 0 else control rootX (lowPair y) (lowPair x) :=
  liftedQ_action _ _ 2 rootQ (by decide +kernel) rootQ_val _ _ hx

def controlledT (a b : Bool) : Q := if a && b then timesT one else one

theorem controlledT_val (a b : Bool) : (controlledT a b).val = if a && b then ζ else 1 := by
  cases a <;> cases b <;> simp [controlledT]

theorem fig10_action (x y : Reg 3) (hx : x 2 = false) :
    matrix fig10 y x = if y=x then (if x 0 && x 1 then ζ else 1) else 0 := by
  have cert : monomial fig10 cleanThird id (fun u => controlledT (u 0) (u 1)) := by
    decide +kernel
  rw [mono_sound cert x y (by simp [cleanThird,hx]),controlledT_val,id_eq]

def cleanBoth (x : Reg 4) := !x 2 && !x 3

theorem fig14_action (x y : Reg 4) (h₂ : x 2 = false) (h₃ : x 3 = false) :
    matrix fig14 y x = if y=x then (if x 0 && x 1 then ζ else 1) else 0 := by
  have cert : monomial fig14 cleanBoth id (fun u => controlledT (u 0) (u 1)) := by
    decide +kernel
  rw [mono_sound cert x y (by simp [cleanBoth,h₂,h₃]),controlledT_val,id_eq]

private theorem distinct : ζ ≠ 1 := by
  intro h
  have e := phase_four
  rw [h] at e
  norm_num at e

/-- A high third wire acquires a spurious phase even with a clean fourth wire. -/
theorem third_required :
    let x : Reg 4 := ![false,false,true,false]
    matrix fig14 x x ≠ 1 := by
  intro x
  have e : matrix fig14 x x = ζ := by
    apply checked _ _ _ (scale 4 (timesT one))
    · decide +kernel
    · rw [show hcount fig14.word = 4 by decide +kernel,scale_val,timesT_val,one_val,mul_one]
  exact e ▸ distinct

/-- A high fourth wire changes the amplitude even with a clean third wire. -/
theorem fourth_required :
    let x : Reg 4 := ![false,false,false,true]
    matrix fig14 x x ≠ 1 := by
  intro x
  have e : matrix fig14 x x = (1+ζ)/2 := by
    apply checked _ _ _ (scale 2 (plus one (timesT one)))
    · decide +kernel
    · rw [show hcount fig14.word = 4 by decide +kernel,scale_val,plus_val,
        timesT_val,one_val,show (4:ℕ)=2*2 by decide,pow_mul,rTwo_sq]
      ring
  rw [e]
  intro h
  apply distinct
  linear_combination 2*h

end QatlibQuantumCircuits.DepthOpt12.Figures
