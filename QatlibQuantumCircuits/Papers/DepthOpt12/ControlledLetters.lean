module

public import QatlibQuantumCircuits.Papers.DepthOpt12.VerifyTable
public import QatlibQuantumCircuits.Papers.DepthOpt12.ShortDiagrams
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Controlled single-qubit gates in Figures 4, 5 and 12

Figure 5a is exact. Figure 12 supplies the one-stage construction up to ω,
which is removed by the six-letter correction of §4 at zero T cost.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DepthOpt12.Figures

open Check Hardware Qatlib.Foundations.PureStateMath ExactCT14 ExactCT14.CT Matrix Complex
open scoped ComplexConjugate

/-- The first wire controls the local matrix on the second. -/
noncomputable def control (M : Matrix Bool Bool ℂ) : Matrix (Reg 2) (Reg 2) ℂ :=
  Matrix.of fun y x => if y 0 = x 0 then
    (if x 0 then M else 1) (y 1) (x 1) else 0

/-- Controlled-X as the Boolean gate of Qatlib. -/
theorem first_cx (y x : Reg 2) : matrix fig4a y x = CNOT (y 0,y 1) (x 0,x 1) := by
  rw [matrix,← applyGate_eq_mulVec_ket (value fig4a.word).val x y]
  have hv : value fig4a.word = gate (cx (W:=Fin 2) 0 1 (by decide)) := by
    change gate _ * 1 = _
    rw [mul_one]
  rw [hv]
  rw [cx_action]
  simp only [CNOT,permMatrix,cnotFlip,of_apply,Ket,Prod.mk.injEq]
  have h : (bitStep 0 1 y = x) ↔ y 0 = x 0 ∧ y 1 = (x 1 ^^ x 0) := by
    have f (u v : Reg 2) : u=v ↔ u 0=v 0 ∧ u 1=v 1 := by
      constructor
      · rintro rfl; simp
      · rintro ⟨ha,hb⟩
        funext i; fin_cases i
        · exact ha
        · exact hb
    rw [f]
    simp [bitStep]
    intro h0
    rw [h0]
    exact (show ∀ a b c : Bool, ((a ^^ b) = c) ↔ (a = (c ^^ b)) by decide) _ _ _
  exact if_congr h rfl rfl

def encoded2 (low high : Bool → Bool → Q) (x y : Reg 2) : Q :=
  if y 0 = x 0 then (if x 0 then high else low) (y 1) (x 1) else zero

def identityQ (y x : Bool) : Q := if y=x then one else zero
def signQ (y x : Bool) : Q := if y && x then minus one else one
def rootIdentity (y x : Bool) : Q := scale 1 (identityQ y x)

theorem control_sound (D : Diagram 2) (M : Matrix Bool Bool ℂ)
    (k : ℕ) (lo hi : Bool → Bool → Q) (z : ℂ)
    (cert : table D total k (encoded2 lo hi))
    (elo : ∀ y x, (lo y x).val / rTwo^k = z * (1 : Matrix Bool Bool ℂ) y x)
    (ehi : ∀ y x, (hi y x).val / rTwo^k = z * M y x) :
    matrix D = z • control M := by
  ext y x
  rw [table_sound cert x y rfl,Matrix.smul_apply,smul_eq_mul,control,of_apply]
  unfold encoded2
  split
  · split
    · exact ehi _ _
    · exact elo _ _
  · simp

theorem fig5a_action : matrix fig5a = control Hadamard := by
  rw [← one_smul ℂ (control Hadamard)]
  apply control_sound _ _ 1 rootIdentity signQ
  · decide +kernel
  · intro y x
    rw [rootIdentity,scale_val,mul_div_cancel_left₀ _ (pow_ne_zero _ rTwo_ne)]
    cases y <;> cases x <;> simp [identityQ,one_apply]
  · intro y x
    cases y <;> cases x <;> simp [signQ,Hadamard,rTwo,div_eq_mul_inv]

/-- The diagram with a single T stage has a global factor ω. -/
theorem fig12_phase : matrix fig12 = ζ • control Hadamard := by
  apply control_sound _ _ 1 (fun y x => timesT (rootIdentity y x)) (fun y x => timesT (signQ y x))
  · decide +kernel
  · intro y x
    rw [timesT_val,rootIdentity,scale_val,mul_div_assoc,mul_div_cancel_left₀ _ (pow_ne_zero _ rTwo_ne)]
    cases y <;> cases x <;> simp [identityQ,one_apply]
  · intro y x
    cases y <;> cases x <;> simp [signQ,Hadamard,rTwo,div_eq_mul_inv]

/-- A Clifford-only prefix restores the exact controlled-H matrix. -/
theorem fig12_corrected :
    (value (correction (0 : Fin 2) ++ fig12.word)).val = control Hadamard := by
  rw [product_append]
  change (value (correction (0 : Fin 2))).val * matrix fig12 = _
  rw [correction_eq,fig12_phase,Matrix.smul_mul,Matrix.one_mul,smul_smul,phase_norm,one_smul]

def pQ (y x : Bool) : Q := if y then timesP (identityQ y x) else identityQ y x

theorem fig5b_action : matrix fig5b = control S := by
  rw [← one_smul ℂ (control S)]
  apply control_sound _ _ 0 identityQ pQ
  · decide +kernel
  · intro y x; cases y <;> cases x <;> simp [identityQ,one_apply]
  · intro y x; cases y <;> cases x <;> simp [pQ,identityQ,phase_diagonal]

end QatlibQuantumCircuits.DepthOpt12.Figures
