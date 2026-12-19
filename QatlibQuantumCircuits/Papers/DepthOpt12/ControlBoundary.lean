module

public import QatlibQuantumCircuits.Papers.DepthOpt12.ControlCompiler

/-!
# Two boundary checks for the controlled approximation statement

Multiplication by a global phase before adjoining a control can become a
relative phase. Even an alternative implementation cannot always retain
the prescribed gate count at zero phase-insensitive error.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.DepthOpt12.Control

open Hardware Figures Qatlib.Foundations.PureStateMath Matrix
open scoped ComplexConjugate

/-- The two copies of the zero projector printed in footnote 4. -/
def printed (M : Matrix Bool Bool ℂ) : Matrix (Reg 2) (Reg 2) ℂ :=
  Matrix.of fun y x => if y 0 = false ∧ x 0 = false then
    (1 + M : Matrix Bool Bool ℂ) (y 1) (x 1) else 0

theorem printed_not_unitary (M : Matrix Bool Bool ℂ) :
    printed M ∉ unitaryGroup (Reg 2) ℂ := by
  intro h
  have e := mem_unitaryGroup_iff'.mp h
  let x : Reg 2 := ![true,false]
  have z (y : Reg 2) : printed M y x = 0 := by simp [printed,x]
  have f := congrArg (fun N : Matrix (Reg 2) (Reg 2) ℂ => N x x) e
  simp [mul_apply,z] at f

theorem empty_cost {W : Type*} (w : List (Instr W)) (h : bill w = emptyBill) : w = [] := by
  cases w with
  | nil => rfl
  | cons g w =>
    obtain ⟨i,g⟩ := g
    cases g <;> simp [bill,Bill.plus,price,emptyBill] at h

/-- An empty word implements −I up to phase, but no word with cost A0
implements controlled-(−I) up to phase. -/
theorem phase_error_counterexample :
    PhaseEquivalent (1 : Matrix Bool Bool ℂ) (-1) ∧
    (-1 : Matrix Bool Bool ℂ) ∈ unitaryGroup Bool ℂ ∧
    ∀ w : List (Instr (Fin 2)), bill w = gateCost emptyBill →
      ¬ PhaseEquivalent (value w).val (Figures.control (-1)) := by
  refine ⟨⟨-1,by simp,by simp⟩,?_,?_⟩
  · rw [mem_unitaryGroup_iff]; simp
  · intro w h
    rw [empty_cost w h,product_nil]
    rintro ⟨z,_,e⟩
    change Figures.control (-1) = z • (1 : Matrix (Reg 2) (Reg 2) ℂ) at e
    have atBit (b : Bool) := congrArg
      (fun N : Matrix (Reg 2) (Reg 2) ℂ => N ![b,false] ![b,false]) e
    have p := atBit true
    have q := atBit false
    simp [Figures.control] at p q
    norm_num [← q] at p

end QatlibQuantumCircuits.DepthOpt12.Control
