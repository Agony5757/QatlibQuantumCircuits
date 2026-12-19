module

public import QatlibQuantumCircuits.Papers.DepthOpt12.ControlledLetters

/-!
# Controlled Paulis, the square root of X, and the W gate

All equalities include absolute phases. On the odd-parity subspace the
ordered basis for W is 01, 10.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DepthOpt12.Figures

open Check Hardware Qatlib.Foundations.PureStateMath ExactCT14 Matrix Complex

noncomputable def yGate : Matrix Bool Bool ℂ :=
  Matrix.of fun y x => if y=x then 0 else if y then I else -I

noncomputable def zGate : Matrix Bool Bool ℂ :=
  Matrix.of fun y x => if y=x then (if x then -1 else 1) else 0

def yQ (y x : Bool) : Q := if y=x then zero else if y then timesP one else timesPd one

def zQ (y x : Bool) : Q := if y then minus (identityQ y x) else identityQ y x

theorem fig4b_action : matrix fig4b = control yGate := by
  rw [← one_smul ℂ (control yGate)]
  apply control_sound _ _ 0 identityQ yQ
  · decide +kernel
  · intro y x; cases y <;> cases x <;> simp [identityQ,one_apply]
  · intro y x; cases y <;> cases x <;> simp [yQ,yGate]

theorem fig4c_action : matrix fig4c = control zGate := by
  rw [← one_smul ℂ (control zGate)]
  apply control_sound _ _ 0 identityQ zQ
  · decide +kernel
  · intro y x; cases y <;> cases x <;> simp [identityQ,one_apply]
  · intro y x; cases y <;> cases x <;> simp [zQ,zGate,identityQ]

noncomputable def rootX : Matrix Bool Bool ℂ :=
  Matrix.of fun y x => (1 + if y=x then I else -I)/2

theorem rootX_sq : rootX * rootX = Matrix.of (fun y x : Bool => if y=x then 0 else (1 : ℂ)) := by
  ext y x
  cases y <;> cases x <;> simp [rootX,mul_apply] <;> ring_nf <;> norm_num [I_sq]

def rootQ (y x : Bool) := plus one (if y=x then timesP one else timesPd one)

theorem rootQ_val (y x : Bool) : (rootQ y x).val / rTwo^2 = rootX y x := by
  cases y <;> cases x <;> simp [rootQ,rootX,rTwo_sq]

theorem fig5c_action : matrix fig5c = control rootX := by
  rw [← one_smul ℂ (control rootX)]
  apply control_sound _ _ 2 (fun y x => scale 2 (identityQ y x)) rootQ
  · decide +kernel
  · intro y x
    rw [scale_val,mul_div_cancel_left₀ _ (pow_ne_zero _ rTwo_ne)]
    cases y <;> cases x <;> simp [identityQ,one_apply]
  · intro y x; rw [rootQ_val,one_mul]

noncomputable def wGate : Matrix (Reg 2) (Reg 2) ℂ :=
  Matrix.of fun y x => if x 0 = x 1 then (1 : Matrix (Reg 2) (Reg 2) ℂ) y x
    else if y 0 = y 1 then 0 else Hadamard (y 0) (x 0)

def wQ (x y : Reg 2) : Q :=
  if x 0 = x 1 then (if y=x then scale 1 one else zero)
    else if y 0 = y 1 then zero else signQ (y 0) (x 0)

theorem fig6_action : matrix fig6 = wGate := by
  have cert : table fig6 total 1 wQ := by decide +kernel
  ext y x
  rw [table_sound cert x y rfl,wGate,of_apply,wQ]
  split
  · rw [one_apply]
    split
    · rw [scale_val,one_val,mul_one,div_self (pow_ne_zero _ rTwo_ne)]
    · simp
  · split
    · simp
    · cases y 0 <;> cases x 0 <;> simp [signQ,Hadamard,rTwo,div_eq_mul_inv]

end QatlibQuantumCircuits.DepthOpt12.Figures
