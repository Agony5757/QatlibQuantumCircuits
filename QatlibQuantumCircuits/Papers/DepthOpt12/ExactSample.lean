module

public import QatlibQuantumCircuits.Papers.DepthOpt12.LayerSubsets
import Mathlib.Tactic.Linarith

/-!
# Exact probes for comparing finite lists of layers

The integral coefficients in 1, ω, ω², ω³ are unique. Consequently three
chosen amplitudes, scaled to a common denominator, can certify that a finite
family has distinct matrices. No floating point or genericity hypothesis is
needed.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DepthOpt12.Check

open Hardware ExactCT14 Qatlib.Foundations.PureStateMath

theorem numerator_injective : Function.Injective Coeff.val := by
  intro x y h
  let p := plus x (minus y)
  have he : p.val = 0 := by unfold p; rw [plus_val,minus_val,h,add_neg_cancel]
  have hn := p.norm.symm
  rw [he] at hn
  have hz : p.mass = 0 := (quadratic_eq (a:=p.mass) (b:=p.cross) (c:=0) (d:=0)
    (by simpa using hn)).1
  have ha : p.a=0 := by
    unfold Coeff.mass at hz
    exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg p.b,sq_nonneg p.c,sq_nonneg p.d])
  have hb : p.b=0 := by
    unfold Coeff.mass at hz
    exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg p.a,sq_nonneg p.c,sq_nonneg p.d])
  have hc : p.c=0 := by
    unfold Coeff.mass at hz
    exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg p.a,sq_nonneg p.b,sq_nonneg p.d])
  have hd : p.d=0 := by
    unfold Coeff.mass at hz
    exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg p.a,sq_nonneg p.b,sq_nonneg p.c])
  cases x; cases y
  simp [p,plus,minus] at ha hb hc hd
  congr <;> omega

variable {n : ℕ}

def probe (d : ℕ) (ψ : Reg n → Q) (x : Reg n) (u : List (Instr (Fin n))) :=
  scale (d-hcount u) (eval u ψ x)

theorem probe_val (d : ℕ) (ψ : Reg n → Q) (x : Reg n) {u : List (Instr (Fin n))}
    (h : hcount u ≤ d) :
    (probe d ψ x u).val = rTwo^d * ApplyGate (value u).val (fun y => (ψ y).val) x := by
  rw [probe,scale_val,eval_val,← mul_assoc,← pow_add,Nat.sub_add_cancel h]

theorem probe_eq (d : ℕ) (ψ : Reg n → Q) (x : Reg n) {u v : List (Instr (Fin n))}
    (hu : hcount u ≤ d) (hv : hcount v ≤ d) (e : value u = value v) :
    probe d ψ x u = probe d ψ x v := by
  apply numerator_injective
  rw [probe_val _ _ _ hu,probe_val _ _ _ hv,e]

/-- Distinct integer scores imply distinct matrices if equal matrices
give equal scores in the finite list. No converse is assumed. -/
theorem distinguish {α β γ : Type*} {l : List α} (f : α → β) (g : α → γ)
    (h : ∀ u ∈ l, ∀ v ∈ l, f u = f v → g u = g v) (hd : (l.map g).Nodup) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons u l ih =>
    rw [List.map_cons,List.nodup_cons] at hd ⊢
    refine ⟨?_,ih (fun a ha b hb => h a (by simp [ha]) b (by simp [hb])) hd.2⟩
    intro hm
    obtain ⟨v,hv,he⟩ := List.mem_map.mp hm
    exact hd.1 (List.mem_map.mpr ⟨v,hv,h v (by simp [hv]) u List.mem_cons_self he⟩)

end QatlibQuantumCircuits.DepthOpt12.Check
