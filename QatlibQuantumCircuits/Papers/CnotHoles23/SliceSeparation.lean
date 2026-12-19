module

public import QatlibQuantumCircuits.Papers.CnotHoles23.SliceBound
public import QatlibQuantumCircuits.Papers.CnotHoles23.FrontInsert

/-!
# An unbounded gap for fixed naïve slice boundaries

Insert arbitrary black boxes on wire 2 between identical CNOTs on 0 and 1.
The global circuit cancels every pair. A method preserving the parity of
each particular interval must retain at least one CNOT per occurrence.
The argument concerns those fixed slices, not all ways to choose slices.
-/

@[expose] public section

namespace QatlibQuantumCircuits.CnotHoles23.Slices

open BinaryCircuit Matrix
open Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Concepts.CircuitLang.QueryWords

variable {H : Type*}

def pulse : Cnot (Fin 3) := ⟨0,1,by decide⟩

def interleaved : List H → Word (Fin 3) H
  | [] => []
  | h::t => .cx pulse :: .hole 2 h :: interleaved t

def boxes (hs : List H) : Word (Fin 3) H := hs.map (Event.hole 2)

theorem interleaved_count (hs : List H) :
    (cnotList (interleaved hs)).length = hs.length ∧ cnotList (boxes hs) = [] ∧
    cuts (interleaved hs) = cuts (boxes hs) := by
  induction hs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons h t ih => simp [interleaved,cnotList,boxes,cuts] at ih ⊢; exact ih

theorem pulse_needed {gs : List (Cnot (Fin 3))}
    (h : circuitParity [pulse] = circuitParity gs) : 1 ≤ gs.length := by
  cases gs with
  | cons => simp
  | nil =>
    have e := congrArg (fun A : Mat (Fin 3) => A 1 0) h
    simp [circuitParity,pulse,Cnot.parity,Matrix.transvection] at e

theorem slice_lower (hs : List H) {s : Parts (Fin 3) H}
    (h : List.Forall₂ SameEntry (split [] (interleaved hs)) s) :
    hs.length ≤ (cnotList (flatten s)).length := by
  induction hs generalizing s with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    change List.Forall₂ SameEntry (.inl [pulse] :: .inr (2,a) :: split [] (interleaved l)) s at h
    cases h with
    | @cons _ b _ _ hb ht =>
      cases b with
      | inr => contradiction
      | inl gs =>
        have he := pulse_needed (gs:=gs) hb
        cases ht with
        | @cons _ c _ t hc h =>
          cases c with
          | inl => contradiction
          | inr x =>
            rw [flatten,cnotList_append,cnotList_block,List.length_append,List.length_cons]
            change l.length + 1 ≤ gs.length + (cnotList (flatten t)).length
            have hl := ih h
            omega

theorem double_pulse (x : Bits (Fin 3)) : toggle pulse (toggle pulse x) = x := by
  have h := congrArg (fun A : Mat (Fin 3) => A *ᵥ x) pulse.parity_sq
  change (pulse.parity*pulse.parity) *ᵥ x = 1 *ᵥ x at h
  rw [← Matrix.mulVec_mulVec,Cnot.parity_mulVec,Cnot.parity_mulVec,one_mulVec] at h
  exact h

theorem cancel_pair (p : H → Local) (a b : H) (t : List H) (ψ : Amplitudes (Fin 3)) :
    play p (interleaved (a::b::t)) ψ =
    play p (interleaved t) (localAction 2 (p b) (localAction 2 (p a) ψ)) := by
  change play p (interleaved t) (localAction 2 (p b)
    (step p (localAction 2 (p a) (step p ψ (.cx pulse))) (.cx pulse))) = _
  rw [skip_commute _ _ _ (show skips (2:Fin 3) (.cx (H:=H) pulse) from ⟨by decide,by decide⟩)]
  have e : step p (step p ψ (.cx pulse)) (.cx pulse) = ψ := by
    funext x
    simp only [step,Function.comp_apply,double_pulse]
  rw [e]

theorem global_saving (hs : List H) (he : Even hs.length) (p : H → Local) (ψ : Amplitudes (Fin 3)) :
    play p (interleaved hs) ψ = play p (boxes hs) ψ := by
  induction hs using List.twoStepInduction generalizing ψ with
  | nil => rfl
  | singleton a => simp at he
  | cons_cons a b l ih =>
    rw [cancel_pair]
    have hh : Even l.length := by
      obtain ⟨k,hk⟩ := he
      rw [List.length_cons,List.length_cons] at hk
      exact ⟨k-1,by omega⟩
    exact ih hh _

theorem arbitrarily_many (m : ℕ) :
    ∃ w v : Word (Fin 3) (Fin (2*m)), (cnotList w).length = 2*m ∧
      cnotList v = [] ∧ cuts w = cuts v ∧
      (∀ p ψ, Run 1 (physical p w) ψ = Run 1 (physical p v) ψ) ∧
      ∀ s, List.Forall₂ SameEntry (split [] w) s → 2*m ≤ (cnotList (flatten s)).length := by
  let hs := List.finRange (2*m)
  have h : hs.length = 2*m := List.length_finRange
  obtain ⟨he,hv,hc⟩ := interleaved_count hs
  refine ⟨_,_,he.trans h,hv,hc,?_,?_⟩
  · intro p ψ
    rw [run_denote,run_denote,physical_eq p
      (funext (global_saving hs (by rw [h]; exact even_two_mul _) p))]
  · intro s hs'
    exact h.ge.trans (slice_lower hs hs')

end QatlibQuantumCircuits.CnotHoles23.Slices
