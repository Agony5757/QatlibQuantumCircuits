module

public import QatlibQuantumCircuits.Papers.DepthOpt12.ProbeCut
import Mathlib.Tactic.LinearCombination

/-!
# An integer probe insensitive to overall phase

Take one fixed cyclotomic vector, apply the word, form an integer linear
combination of all four outputs, and compare its squared norm. Each
candidate in a table has at most eight Hadamards. Multiplication by 256
therefore leaves two integer coordinates. We keep one linear combination
of these coordinates as a necessary comparison, never as a positive test.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DepthOpt12.PairProbe

open Hardware Check Matrix ExactCT14 Qatlib.Foundations.PureStateMath
open scoped ComplexConjugate

abbrev Word := List (Instr (Fin 2))

def seed (x : Reg 2) : Q :=
  if x 0 then (if x 1 then ⟨49,82,77,9⟩ else ⟨98,137,64,103⟩)
  else (if x 1 then ⟨74,97,103,41⟩ else ⟨61,44,9,41⟩)

def weight (k : ℤ) (q : Q) : Q := ⟨k*q.a,k*q.b,k*q.c,k*q.d⟩

theorem weight_val (k : ℤ) (q : Q) : (weight k q).val = k*q.val := by
  simp only [weight,Coeff.val,coord]
  push_cast
  ring

def numerator (w : Word) :=
  let v := eval w seed
  plus (plus (v ![false,false]) (weight 17 (v ![false,true])))
    (plus (weight 55 (v ![true,false])) (weight 317 (v ![true,true])))

noncomputable def output (w : Word) : ℂ :=
  let v := ApplyGate (value w).val (fun x => (seed x).val)
  v ![false,false] + 17*v ![false,true] + 55*v ![true,false] + 317*v ![true,true]

theorem numerator_val (w : Word) : (numerator w).val = rTwo^hcount w * output w := by
  simp only [numerator,plus_val,weight_val,eval_val,output]
  push_cast
  ring

def rational (w : Word) : ℤ := 2^(8-hcount w) * (numerator w).mass
def irrational (w : Word) : ℤ := 2^(8-hcount w) * (numerator w).cross

theorem integral_value (w : Word) (hw : hcount w ≤ 8) :
    (rational w : ℂ) + irrational w * rTwo = 2^8 * (conj (output w) * output w) := by
  unfold rational irrational
  push_cast
  rw [mul_assoc,← mul_add,← Coeff.norm,numerator_val,map_mul,map_pow,conj_rTwo,
    mul_mul_mul_comm (rTwo^_),← mul_pow,← pow_two rTwo,rTwo_sq,
    ← mul_assoc,← pow_add,Nat.sub_add_cancel hw]

theorem output_scale {u v : Word} {z : ℂ} (h : (value v).val = z • (value u).val) :
    output v = z*output u := by
  simp only [output,h,ApplyGate,Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul]
  ring

/-- Integer bucket selection. Colliding buckets are always conservative. -/
def bucket (m : ℕ) (u : Word) := ((rational u + 2*irrational u) % (m:ℤ)).toNat

theorem bucket_eq (m : ℕ) {u v : Word} (hu : hcount u ≤ 8) (hv : hcount v ≤ 8)
    (he : PhaseEquivalent (value u).val (value v).val) : bucket m u = bucket m v := by
  obtain ⟨z,hz,h⟩ := he
  have e := integral_value v hv
  rw [output_scale h,map_mul,mul_mul_mul_comm (conj z),hz,one_mul,← integral_value u hu] at e
  obtain ⟨h₁,h₂⟩ := quadratic_eq e
  rw [bucket,bucket,h₁,h₂]

end QatlibQuantumCircuits.DepthOpt12.PairProbe
