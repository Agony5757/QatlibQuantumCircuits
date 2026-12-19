module

public import QatlibQuantumCircuits.Papers.DepthOpt12.ReverseLayers

/-!
# A clean controlled implementation of an arbitrary unitary

States are pairs of data amplitudes, including arbitrary coherent
superpositions across the control bit. The work register can be empty.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.DepthOpt12.Control

open Hardware Qatlib.Foundations.PureStateMath Matrix

abbrev Line (W A : Type*) := Option W ⊕ A
abbrev State (W : Type*) := Bool → QState (Register W)

variable {W A : Type*}

def flag : Line W A := .inl none

def data (i : W) : Line W A := .inl (some i)

def aux (a : A) : Line W A := .inr a

def payload (x : Register (Line W A)) : Register W := x ∘ data

def Clean (x : Register (Line W A)) : Prop := ∀ a, x (aux a) = false

open scoped Classical in
def load (ψ : State W) (x : Register (Line W A)) : ℂ :=
  if Clean x then ψ (x flag) (payload x) else 0

variable [DecidableEq W] [Fintype W]

/-- Ideal controlled action on the two branches of the state. -/
def ideal (U : Space W) (ψ : State W) : State W :=
  fun b => if b then ApplyGate U.val (ψ true) else ψ false

theorem ideal_one (ψ : State W) : ideal 1 ψ = ψ := by
  funext b
  cases b <;> simp [ideal,ApplyGate]

theorem ideal_mul (U V : Space W) (ψ : State W) :
    ideal (U*V) ψ = ideal U (ideal V ψ) := by
  funext b
  cases b
  · rfl
  · exact applyGate_mul U.val V.val (ψ true)

variable [DecidableEq A] [Fintype A]

def Implements (ls : Layers (Line W A)) (U : Space W) : Prop :=
  ∀ ψ : State W, ApplyGate (value ls.flatten).val (load ψ) = load (ideal U ψ)

variable {ls rs : Layers (Line W A)} {U V : Space W}

theorem Implements.empty : Implements ([] : Layers (Line W A)) (1 : Space W) := by
  intro ψ
  simp [ideal_one,ApplyGate]

theorem Implements.join (h : Implements ls U) (g : Implements rs V) :
    Implements (ls++rs) (U*V) := by
  intro ψ
  rw [List.flatten_append,product_append,ideal_mul]
  change ApplyGate ((value _).val * (value _).val) _ = _
  rw [applyGate_mul,g ψ,h (ideal V ψ)]

theorem Implements.back (h : Implements ls U) : Implements (backwards ls) U⁻¹ := by
  intro ψ
  rw [backwards_flat,dagger_value]
  have e := h (ideal U⁻¹ ψ)
  rw [← ideal_mul,mul_inv_cancel,ideal_one] at e
  calc
    _ = ApplyGate ((value ls.flatten)⁻¹).val (ApplyGate (value ls.flatten).val
        (load (A:=A) (ideal U⁻¹ ψ))) := by rw [e]
    _ = _ := by
      rw [← applyGate_mul]
      have f : ((value ls.flatten)⁻¹).val * (value ls.flatten).val = 1 :=
        congrArg Subtype.val (inv_mul_cancel (value ls.flatten))
      rw [f,ApplyGate,one_mulVec]

theorem Implements.run (h : Implements ls U) (ψ : State W) :
    Qatlib.Foundations.QueryWordCore.Circuit.Run 1 (compile ls.flatten) (load ψ) =
      load (ideal U ψ) := by
  rw [run_value,h ψ]

open scoped Classical in
omit [Fintype W] [Fintype A] in
theorem load_update (ψ : State W) (x : Register (Line W A)) (i : W) (b : Bool) :
    load ψ (Function.update x (data i) b) =
      if Clean x then ψ (x flag) (Function.update (payload x) i b) else 0 := by
  classical
  have e : payload (Function.update x (data i) b) = Function.update (payload x) i b := by
    funext j
    simp [payload,data,Function.update_apply]
  have c : Clean (Function.update x (data i) b) ↔ Clean x := by
    simp [Clean,aux,data]
  rw [load,e]
  simp only [c]
  simp [flag,data]

theorem single (g : Instr W)
    (h : ∀ (ψ : State W) (x : Register (Line W A)),
      ApplyGate (value ls.flatten).val (load ψ) x =
      if x flag then ApplyGate (localMat g (payload x))
        (fun b => load ψ (Function.update x (data g.1) b)) (payload x g.1) else load ψ x) :
    Implements ls (gate g) := by
  intro ψ
  funext x
  rw [h]
  cases hf : x flag
  · simp [load,ideal,hf]
  · by_cases hc : Clean x
    · simp only [load_update,hc,hf,↓reduceIte]
      rw [load,ite_eq_left hc,hf]
      exact (gate_at g (ψ true) (payload x)).symm
    · simp only [load_update,hc,↓reduceIte]
      simp [load,hc,ApplyGate,mulVec,dotProduct]

end QatlibQuantumCircuits.DepthOpt12.Control
