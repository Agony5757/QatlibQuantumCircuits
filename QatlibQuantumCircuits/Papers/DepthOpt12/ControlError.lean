module

public import QatlibQuantumCircuits.Papers.DepthOpt12.ControlCompiler

/-!
# Error transfer in a phase-sensitive operator norm

The norm bound is expressed by its squared inequality on every input
vector. It holds with exactly the same admissible tolerances on the clean
subspace of either compiled circuit. The zero control branch has zero error.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.DepthOpt12.Control

open Hardware Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

variable {I W A : Type*}

def mass [Fintype I] (v : QState I) : ℝ := ∑ i, ‖v i‖^2

theorem mass_nonneg [Fintype I] (v : QState I) : 0 ≤ mass v :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

def pack (p : Bool × Register W) : Register (Line W A)
  | .inl none => p.1
  | .inl (some i) => p.2 i
  | .inr _ => false

theorem pack_inj : Function.Injective (pack (W:=W) (A:=A)) := by
  intro p q h
  exact Prod.ext (congrFun h flag) (funext fun i => congrFun h (data i))

theorem pack_clean {x : Register (Line W A)} (h : Clean x) :
    x ∈ Set.range pack := by
  refine ⟨(x flag,payload x),?_⟩
  funext i
  rcases i with (_|i)|a
  · rfl
  · rfl
  · exact (h a).symm

theorem load_pack (ψ : State W) (p : Bool × Register W) :
    load ψ (pack (A:=A) p) = ψ p.1 p.2 := by
  have h : Clean (pack (A:=A) p) := fun _ => rfl
  rw [load,ite_eq_left h]
  rfl

theorem load_sub (ψ φ : State W) :
    load (A:=A) ψ - load φ = load (ψ - φ) := by
  funext x
  by_cases h : Clean x <;> simp [load,h]

variable [DecidableEq W] [Fintype W]

/-- The clean extension preserves the squared Euclidean norm, including
all work-bit rows, for any finite workspace. -/
theorem load_mass [DecidableEq A] [Fintype A] (ψ : State W) :
    mass (load (A:=A) ψ) = mass (ψ true) + mass (ψ false) := by
  have e := Fintype.sum_of_injective pack (pack_inj (A:=A) (W:=W))
    (fun p => ‖ψ p.1 p.2‖^2) (fun x => ‖load ψ x‖^2)
    (by
      intro x hx
      have h : ¬Clean x := fun hc => hx (pack_clean hc)
      simp [load,h]) (fun p => by rw [load_pack])
  rw [Fintype.sum_prod_type,Fintype.sum_bool] at e
  exact e.symm

/-- A squared operator-norm inequality at a specified nonnegative tolerance. -/
def Approx (U V : Space W) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ∀ v : QState (Register W),
    mass (ApplyGate U.val v - ApplyGate V.val v) ≤ ε^2 * mass v

theorem error_mass [DecidableEq A] [Fintype A] (U V : Space W) (ψ : State W) :
    mass (load (A:=A) (ideal U ψ) - load (ideal V ψ)) =
    mass (ApplyGate U.val (ψ true) - ApplyGate V.val (ψ true)) := by
  rw [load_sub,load_mass]
  simp [ideal,mass]

/-- Exact equivalence of tolerances, stronger than just a forward bound. -/
theorem controlled_error_iff (fast : Bool) (w : List (Instr W)) (U : Space W) (ε : ℝ) :
    Approx (value w) U ε ↔ 0 ≤ ε ∧ ∀ ψ : State W,
    mass (Run 1 (compile (program fast w).flatten) (load ψ) - load (ideal U ψ)) ≤
      ε^2 * mass (load (A:=Fin (workspace (bill w))) ψ) := by
  simp only [(program_correct fast w).2.2.2,error_mass,load_mass]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h ψ
    exact (h (ψ true)).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mass_nonneg _)) (sq_nonneg _))
  · intro h v
    simpa [mass] using h (fun b => if b then v else 0)

end QatlibQuantumCircuits.DepthOpt12.Control
