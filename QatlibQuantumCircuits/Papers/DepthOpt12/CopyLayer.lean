module

public import QatlibQuantumCircuits.Papers.DepthOpt12.Placement

/-!
# Computing a second set of parities on clean wires

A matching of CNOTs embeds |x,0⟩ as |x,x⟩. This is a linear basis
encoding, with no assumption that the two registers are independent.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.DepthOpt12.Duplicate

open Hardware Matrix Qatlib.Foundations.PureStateMath

variable {W : Type*} [DecidableEq W] [Fintype W]

def run (u : List (Instr W)) (ψ : QState (Register W)) := ApplyGate (value u).val ψ

theorem run_append (u v : List (Instr W)) (ψ : QState (Register W)) :
    run (u++v) ψ = run u (run v ψ) := by
  unfold run
  rw [product_append]
  exact applyGate_mul _ _ _

@[simp] theorem run_cancel (u : List (Instr W)) (ψ : QState (Register W)) :
    run u (run (dagger u) ψ) = ψ := by
  unfold run
  rw [← applyGate_mul,dagger_value]
  have e : (value u).val * ((value u)⁻¹).val = 1 :=
    congrArg Subtype.val (mul_inv_cancel (value u))
  rw [e,ApplyGate,one_mulVec]

@[simp] theorem cancel_run (u : List (Instr W)) (ψ : QState (Register W)) :
    run (dagger u) (run u ψ) = ψ := by
  unfold run
  rw [← applyGate_mul,dagger_value]
  have e : ((value u)⁻¹).val * (value u).val = 1 :=
    congrArg Subtype.val (inv_mul_cancel (value u))
  rw [e,ApplyGate,one_mulVec]

variable {n : ℕ}

def left : Fin n ↪ Ports n := ⟨Sum.inl,Sum.inl_injective⟩
def right : Fin n ↪ Ports n := ⟨Sum.inr,Sum.inr_injective⟩

def first (x : Register (Ports n)) : Reg n := x ∘ left
def last (x : Register (Ports n)) : Reg n := x ∘ right

def pad (ψ : QState (Reg n)) (x : Register (Ports n)) : ℂ :=
  if last x = fun _ => false then ψ (first x) else 0

def copy (n : ℕ) := links (Equiv.refl (Fin n))

theorem left_bit (p : Equiv.Perm (Fin n)) (l : List (Fin n)) (x : Register (Ports n)) :
    first (l.foldl (tick p) x) = first x := by
  induction l generalizing x with
  | nil => rfl
  | cons j l ih =>
    rw [List.foldl_cons,ih]
    funext i
    simp [first,left,tick,bitStep]

theorem copy_action (ψ : QState (Reg n)) (x : Register (Ports n)) :
    run (copy n) (pad ψ) x = if first x = last x then ψ (first x) else 0 := by
  let p := Equiv.refl (Fin n)
  have e (i : Fin n) : last ((List.finRange n).foldl (tick p) x) i = (last x i ^^ first x i) := by
    have he :=
      right_bit p _ (List.nodup_finRange n) x i
    rw [ite_eq_left (List.mem_finRange _)] at he
    exact he
  have h : last ((List.finRange n).foldl (tick p) x) = (fun _ => false) ↔ first x = last x := by
    rw [funext_iff,funext_iff]
    simp only [e]
    exact forall_congr' (fun i => by cases last x i <;> cases first x i <;> simp)
  change ApplyGate (value ((List.finRange n).map (link p))).val _ _ = _
  rw [matching_action,pad,left_bit]
  exact if_congr h rfl rfl

theorem patch_left (x : Register (Ports n)) (y : Reg n) : first (patch left x y) = y :=
  funext fun i => patch_apply left x y i

theorem last_left (x : Register (Ports n)) (y : Reg n) : last (patch left x y) = last x := by
  funext i
  exact Function.extend_apply' y x (right i) (by simp [left,right])

theorem run_pad (u : List (Instr (Fin n))) (ψ : QState (Reg n)) :
    run (u.map (place left)) (pad ψ) = pad (run u ψ) := by
  funext x
  rw [run,place_action]
  have e : pad ψ ∘ patch left x = if last x = fun _ => false then ψ else 0 := by
    funext y
    simp [pad,last_left,patch_left,ite_apply]
  rw [e,pad]
  split
  · rfl
  · simp [ApplyGate]

end QatlibQuantumCircuits.DepthOpt12.Duplicate
