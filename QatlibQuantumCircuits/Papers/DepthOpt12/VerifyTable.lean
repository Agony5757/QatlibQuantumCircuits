module

public import QatlibQuantumCircuits.Papers.DepthOpt12.Diagram

/-!
# From finite arithmetic checks to whole circuit equations

A column predicate can restrict inputs to a clean subspace. Every output
row is still checked. Entries are scaled by one common power of the positive
square root of two, so the certificates compare exact integers.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DepthOpt12.Check

open Qatlib.Foundations.PureStateMath ExactCT14 Hardware Matrix

variable {n : ℕ}

/-- A diagram denotes its ordinary schedule. All verified T schedules agree. -/
noncomputable def matrix (D : Diagram n) := (value D.word).val

/-- Integer check on every requested input column and every output row. -/
def table (D : Diagram n) (clean : Reg n → Bool) (k : ℕ) (q : Reg n → Reg n → Q) : Bool :=
  decide (k ≤ hcount D.word) && allBits n (fun x => !clean x || allBits n (fun y =>
    same (eval D.word (column x) y) (scale (hcount D.word-k) (q x y))))

/-- Recover a normalized complex matrix entry from a successful check. -/
theorem table_sound {D : Diagram n} {clean : Reg n → Bool} {k : ℕ} {q : Reg n → Reg n → Q}
    (h : table D clean k q) (x y : Reg n) (hx : clean x) :
    matrix D y x = (q x y).val / rTwo^k := by
  obtain ⟨le,hb⟩ := Bool.and_eq_true _ _ |>.mp h
  have hc := (allBits_iff _ _).mp hb x
  simp only [hx,Bool.not_true,Bool.false_or] at hc
  have e := (allBits_iff _ _).mp hc y
  apply checked _ _ _ _ _ e
  rw [scale_val]
  have hk : k ≤ hcount D.word := of_decide_eq_true le
  conv_rhs => lhs; rw [← Nat.sub_add_cancel hk,pow_add]
  rw [mul_assoc,mul_div_cancel₀ _ (pow_ne_zero _ rTwo_ne)]

/-- The special case of a permutation with an exact phase in each column. -/
def monomial (D : Diagram n) (clean : Reg n → Bool) (f : Reg n → Reg n) (z : Reg n → Q) :=
  table D clean 0 fun x y => if y=f x then z x else zero

theorem mono_sound {D : Diagram n} {clean : Reg n → Bool} {f : Reg n → Reg n} {z : Reg n → Q}
    (h : monomial D clean f z) (x y : Reg n) (hx : clean x) :
    matrix D y x = if y=f x then (z x).val else 0 := by
  have e := table_sound (D:=D) (clean:=clean) (k:=0)
    (q:=fun x y => if y=f x then z x else zero) h x y hx
  split <;> rename_i he <;> simpa [he] using e

def total (_ : Reg n) := true

/-- A classical reversible operator, with no phase error on any basis state. -/
def classicalMap (D : Diagram n) (clean : Reg n → Bool) (f : Reg n → Reg n) : Prop :=
  ∀ x y : Reg n, clean x → matrix D y x = if y=f x then 1 else 0

theorem check_classical {D : Diagram n} {clean : Reg n → Bool} {f : Reg n → Reg n}
    (h : monomial D clean f (fun _ => one)) : classicalMap D clean f := by
  intro x y hx
  rw [mono_sound (z:=fun _ => one) h x y hx,one_val]

/-- Basis action of a verified classical map in Qatlib. -/
theorem classicalMap.basis {D : Diagram n} {clean : Reg n → Bool} {f : Reg n → Reg n}
    (h : classicalMap D clean f) (x : Reg n) (hx : clean x) :
    ApplyGate (matrix D) (Ket x) = Ket (f x) := by
  funext y
  rw [applyGate_eq_mulVec_ket (matrix D) x y,h _ _ hx,ket_apply]

/-- For an unrestricted involution, the complete amplitude action is a pullback. -/
theorem classicalMap.involution {D : Diagram n} {f : Reg n → Reg n}
    (h : classicalMap D total f) (hi : Function.Involutive f)
    (ψ : QState (Reg n)) (x : Reg n) : ApplyGate (matrix D) ψ x = ψ (f x) := by
  have e : matrix D = permMatrix f := Matrix.ext fun i j => h j i rfl
  rw [e,applyGate_permMatrix hi]

end QatlibQuantumCircuits.DepthOpt12.Check
