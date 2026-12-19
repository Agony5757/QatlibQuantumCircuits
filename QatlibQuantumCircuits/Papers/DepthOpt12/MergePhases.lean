module

public import QatlibQuantumCircuits.Papers.DepthOpt12.CopyLayer

/-!
# Merging two diagonal layers separated by a reversible bit map

Compute the intermediate parities on the first register and keep the old
ones on a second register. After the joint phase layer, invert the entire
computation and run the bit map on the first register alone.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.DepthOpt12.Duplicate

open Hardware Qatlib.Foundations.PureStateMath ExactCT14.CT Check

variable {n : ℕ}
abbrev Word (n : ℕ) := List (Instr (Fin n))

def Diagonal (u : Word n) : Prop :=
  ∃ f : Reg n → ℂ, ∀ ψ x, run u ψ x = f x * ψ x

def ClassicalWord (u : Word n) : Prop :=
  ∃ a : Reg n → Reg n, ∀ ψ x, run u ψ x = ψ (a x)

theorem Diagonal.join {u v : Word n} (hu : Diagonal u) (hv : Diagonal v) :
    Diagonal (u++v) := by
  obtain ⟨f,hf⟩ := hu
  obtain ⟨g,hg⟩ := hv
  exact ⟨fun x => f x * g x,fun ψ x => by rw [run_append,hf,hg,mul_assoc]⟩

theorem t_diagonal (i : Fin n) : Diagonal [⟨i,.t⟩] := by
  refine ⟨fun x => if x i then ExactCT14.ζ else 1,fun ψ x => ?_⟩
  rw [run,product_cons,product_nil,mul_one,gate_at]
  change ApplyGate T (fun b => ψ (Function.update x i b)) (x i) = _
  rw [t_apply,ph,Function.update_eq_self]
  by_cases h : x i = true <;> simp [h]

open scoped ComplexConjugate in
theorem td_diagonal (i : Fin n) : Diagonal [⟨i,.td⟩] := by
  refine ⟨fun x => if x i then conj ExactCT14.ζ else 1,fun ψ x => ?_⟩
  rw [run,product_cons,product_nil,mul_one,gate_at]
  change ApplyGate (Matrix.conjTranspose T) (fun b => ψ (Function.update x i b)) (x i) = _
  rw [act_td,ph,Function.update_eq_self]
  by_cases h : x i = true <;> simp [h]

theorem ClassicalWord.join {u v : Word n} (hu : ClassicalWord u) (hv : ClassicalWord v) :
    ClassicalWord (u++v) := by
  obtain ⟨f,hf⟩ := hu
  obtain ⟨g,hg⟩ := hv
  exact ⟨fun x => g (f x),fun ψ x => by rw [run_append,hf,hg]⟩

theorem cx_classical (c t : Fin n) (h : c ≠ t) : ClassicalWord [cx c t h] := by
  refine ⟨bitStep c t,fun ψ x => ?_⟩
  rw [run,product_cons,product_nil,mul_one,cx_action]

/-- The data register carries the later layer, the copy the earlier one. -/
def together (v u : Word n) := v.map (place left) ++ u.map (place right)

def prepare (a : Word n) := a.map (place left) ++ copy n

def merged (v a u : Word n) :=
  a.map (place left) ++ dagger (prepare a) ++ together v u ++ prepare a

theorem moved (a : Word n) (f : Reg n → Reg n) (ha : ∀ ψ x, run a ψ x = ψ (f x))
    (ψ : QState (Reg n)) (x : Register (Ports n)) :
    run (prepare a) (pad ψ) x =
      if f (first x) = last x then ψ (f (first x)) else 0 := by
  rw [prepare,run_append,run,place_action]
  change run a _ (first x) = _
  rw [ha,Function.comp_apply,copy_action,patch_left,last_left]

theorem placed_phase {Y : Type*} [Fintype Y] [DecidableEq Y]
    (e : Fin n ↪ Y) (u : Word n) (z : Reg n → ℂ)
    (hu : ∀ ψ x, run u ψ x = z x * ψ x) (ψ : QState (Register Y)) (x : Register Y) :
    run (u.map (place e)) ψ x = z (x ∘ e) * ψ x := by
  rw [run,place_action]
  change run u _ _ = _
  rw [hu,Function.comp_apply,patch_self]

/-- Exact simulation of the original two separated layers, for every state. -/
theorem merge_correct {v a u : Word n} (hv : Diagonal v) (ha : ClassicalWord a)
    (hu : Diagonal u) (ψ : QState (Reg n)) :
    run (merged v a u) (pad ψ) = pad (run (v++a++u) ψ) := by
  obtain ⟨z,hz⟩ := hv
  obtain ⟨f,hf⟩ := ha
  obtain ⟨w,hw⟩ := hu
  let φ := run (v++a++u) ψ
  have e : run (together v u) (run (prepare a) (pad ψ)) =
      run (prepare a) (pad (run (dagger a) φ)) := by
    funext x
    rw [together,run_append,placed_phase left v _ hz,placed_phase right u _ hw,
      moved a f hf,moved a f hf,← hf (run (dagger a) φ),run_cancel]
    unfold φ
    rw [run_append,run_append,hz,hf,hw]
    change z (first x) * (w (last x) * _) = _
    split
    · rename_i h
      rw [← h]
    · simp
  rw [merged,run_append,run_append,run_append,e,cancel_run,run_pad,run_cancel]

end QatlibQuantumCircuits.DepthOpt12.Duplicate
