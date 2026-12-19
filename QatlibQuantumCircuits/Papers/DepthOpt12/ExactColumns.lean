module

public import QatlibQuantumCircuits.Papers.DepthOpt12.Amplitude
public import QatlibQuantumCircuits.Papers.DepthOpt12.StageSearch
public import QatlibQuantumCircuits.Papers.DepthOpt12.Matchings

/-!
# Integer evaluation of small Clifford+T words

The evaluator is justified by the complex action of each legal primitive.
The denominator is a common power of √2 determined by the H count. All
finite diagram checks below use Lean reduction on integer coefficients.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DepthOpt12.Check

open Qatlib.Foundations.PureStateMath ExactCT14 ExactCT14.CT Matrix Hardware
open scoped ComplexConjugate

variable {W : Type} [DecidableEq W]

/-- One integer update, deferring division by √2 to the end. -/
def update (g : Instr W) (v : Register W → Q) (x : Register W) : Q :=
  match g.2 with
  | .h =>
    let y := v (Function.update x g.1 false)
    let z := v (Function.update x g.1 true)
    plus y (if x g.1 then minus z else z)
  | .p => if x g.1 then timesP (v x) else v x
  | .pd => if x g.1 then timesPd (v x) else v x
  | .t => if x g.1 then timesT (v x) else v x
  | .td => if x g.1 then timesTd (v x) else v x
  | .cx j => v (Function.update x g.1 (x g.1 ^^ x j.val))

def hcost (g : Instr W) : ℕ := match g.2 with | .h => 1 | _ => 0

def hcount (w : List (Instr W)) : ℕ := (w.map hcost).sum

def eval : List (Instr W) → (Register W → Q) → Register W → Q
  | [],v => v
  | g::w,v => update g (eval w v)

variable [Fintype W]

private theorem update_val (g : Instr W) (v : Register W → Q) (x : Register W) :
    (update g v x).val = rTwo ^ hcost g * ApplyGate (gate g).val (fun y => (v y).val) x := by
  have hs : ApplyGate (gate g).val (fun y => (v y).val) x =
      ApplyGate (localMat g x) (fun b => (v (Function.update x g.1 b)).val) (x g.1) :=
    gate_at _ _ _
  rw [hs]
  obtain ⟨i,g⟩ := g
  cases g with
  | h =>
    simp only [hcost,update,localMat,Op.mat,mix_apply,mix,pow_one]
    split <;> simp only [plus_val,minus_val,mul_div_cancel₀ _ rTwo_ne,sub_eq_add_neg]
  | cx j =>
    simp only [hcost,update,localMat,Op.mat,x_apply,toggle,pow_zero,one_mul]
  | p | pd | t | td =>
    simp only [hcost,update,localMat,Op.mat,s_apply,t_apply,act_td,act_pd,ph,
      pow_zero,one_mul,Function.update_eq_self]
    split <;> simp

/-- Exact arithmetic semantics for any word, not just gates used by the diagrams. -/
theorem eval_val (w : List (Instr W)) (v : Register W → Q) (x : Register W) :
    (eval w v x).val = rTwo^hcount w * ApplyGate (value w).val (fun y => (v y).val) x := by
  induction w generalizing x with
  | nil => simp [eval,hcount,ApplyGate]
  | cons g w ih =>
    have e : (fun y => (eval w v y).val) =
        rTwo^hcount w • ApplyGate (value w).val (fun y => (v y).val) := funext ih
    rw [eval,update_val,e,product_cons]
    change _ = _ * ApplyGate ((gate g).val * (value w).val) _ _
    rw [applyGate_mul,ApplyGate,mulVec_smul,Pi.smul_apply,smul_eq_mul,
      show hcount (g::w) = hcost g + hcount w by simp [hcount],pow_add,mul_assoc]
    rfl

/-- The unscaled computational basis column. -/
def column (x : Register W) (y : Register W) : Q := if y=x then one else zero

omit [DecidableEq W] in
theorem column_val (x : Register W) : (fun y => (column x y).val) = Ket x := by
  funext y
  unfold column Ket
  split <;> simp

/-- Read an actual matrix entry against its computed integer numerator. -/
theorem coefficient (w : List (Instr W)) (x y : Register W) :
    (eval w (column x) y).val = rTwo^hcount w * (value w).val y x := by
  rw [eval_val,column_val,applyGate_eq_mulVec_ket (value w).val x y]

/-- A per-entry calculation is a proof of the exact normalized matrix. -/
theorem checked (w : List (Instr W)) (x y : Register W) (q : Q) (z : ℂ)
    (h : same (eval w (column x) y) q) (he : q.val = rTwo^hcount w * z) :
    (value w).val y x = z := by
  apply mul_left_cancel₀ (pow_ne_zero (hcount w) rTwo_ne)
  rw [← coefficient,same_eq h,he]

/-- Exhaust the Boolean assignments without assuming any order on amplitudes. -/
def allBits : (n : ℕ) → (Reg n → Bool) → Bool
  | 0,p => p (fun i => Fin.elim0 i)
  | n+1,p => allBits n (fun x => p (Fin.cons false x) && p (Fin.cons true x))

theorem allBits_iff (n : ℕ) (p : Reg n → Bool) : allBits n p = true ↔ ∀ x, p x = true := by
  induction n with
  | zero =>
    constructor
    · intro h x
      have e : x = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
      rw [e]; exact h
    · exact fun h => h _
  | succ n ih =>
    rw [allBits,ih]
    simp only [Bool.and_eq_true]
    constructor
    · intro h y
      obtain ⟨⟨b,x⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).surjective y
      cases b
      · exact (h x).1
      · exact (h x).2
    · exact fun h x => ⟨h _,h _⟩

end QatlibQuantumCircuits.DepthOpt12.Check
