module

public import QatlibQuantumCircuits.Papers.DepthOpt12.PhaseExecution
public import QatlibQuantumCircuits.Papers.DepthOpt12.Schedule

/-!
# The exact-count condition in Lemma 2

A zero parity contributes no phase, but on an unextended register it cannot
be an output coordinate of an invertible binary map. The literal converse
fails already on one bit. Nonzero parities restore the equivalence.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.DepthOpt12.Phase

open Matrix ExactCT14 BinaryCircuit

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Concretely synthesize a prescribed reversible output and nonzero phase list
without auxiliary wires and with the exact requested number of T gates. -/
theorem synthesize {U : Matrix (Bits V) (Bits V) ℂ}
    {M : Matrix V V Bit} {fs : List (Bits V)} (hm : IsUnit M)
    (hn : ∀ f ∈ fs, f ≠ 0) (h : NormalForm U M fs) :
    ∃ w : List (Gate V), tcount w = fs.length ∧ operator w = U := by
  obtain ⟨p,_,ht,he⟩ := schedule_forms (LinearMap.id : Bits V →ₗ[Bit] Bits V)
    Function.injective_id (m:=0) rfl fs hn hm
  refine ⟨p.word,ht,?_⟩
  ext y x
  have e : act p.word x = (M *ᵥ x,exponent fs x) := he x
  rw [entry,e,h]

/-- Corrected exact-count characterization, for the complete complex matrix. -/
theorem exact_iff (U : Matrix (Bits V) (Bits V) ℂ) (k : ℕ) :
    (∃ w : List (Gate V), tcount w = k ∧ operator w = U) ↔
    ∃ (M : Matrix V V Bit) (fs : List (Bits V)), IsUnit M ∧ fs.length = k ∧
      (∀ f ∈ fs, f ≠ 0) ∧ NormalForm U M fs := by
  constructor
  · rintro ⟨w,rfl,rfl⟩
    exact ⟨_,_,extract w⟩
  · rintro ⟨M,fs,hm,rfl,hn,h⟩
    exact synthesize hm hn h

omit [DecidableEq V] in
/-- Dropping artificial zero terms preserves the phase polynomial. -/
theorem filter_zero (fs : List (Bits V)) (x : Bits V) :
    exponent (fs.filter (· ≠ 0)) x = exponent fs x := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    by_cases h : f = 0
    · subst f
      simp [exponent] at ih ⊢
      exact ih
    · simp [exponent,h] at ih ⊢
      exact ih

/-- With zero terms permitted, the converse still gives an upper bound. -/
theorem at_most {U : Matrix (Bits V) (Bits V) ℂ}
    {M : Matrix V V Bit} {fs : List (Bits V)} (hm : IsUnit M) (h : NormalForm U M fs) :
    ∃ w : List (Gate V), tcount w ≤ fs.length ∧ operator w = U := by
  have g : NormalForm U M (fs.filter (· ≠ 0)) := by
    intro x y
    rw [filter_zero,h]
  obtain ⟨w,hw,e⟩ := synthesize hm (by simp) g
  exact ⟨w, hw.le.trans (List.length_filter_le _ _),e⟩

private theorem phase_ne_one : ζ ≠ 1 := by
  intro h
  have h' := phase_four
  rw [h] at h'
  norm_num at h'

/-- No word on one data wire with exactly one T gate implements identity. -/
theorem one_t_not_identity (w : List (Gate Unit)) (hw : tcount w = 1) : operator w ≠ 1 := by
  intro he
  obtain ⟨f,hf⟩ := List.length_eq_one_iff.mp ((forms_length w).trans hw)
  have hn : f ≠ 0 := forms_nonzero w f (by rw [hf];simp)
  have ho : f () = 1 := by
    rcases (show ∀ b : Bit, b=0 ∨ b=1 by decide) (f ()) with h|h
    · exact (hn (funext fun x => by cases x; exact h)).elim
    · exact h
  let x : Bits Unit := fun _ => 1
  have hp : exponent (forms w) x = 1 := by
    rw [hf]
    simp [exponent,dotProduct,x,ho]
    rfl
  have e := entry w x x
  rw [he,one_apply_eq,normal] at e
  simp only [hp,pow_one] at e
  split at e
  · exact phase_ne_one e.symm
  · exact one_ne_zero e

/-- The printed converse permits one identically zero linear function.
It describes the identity, yet no one-T realization on this wire exists. -/
theorem zero_form_counterexample :
    let fs := [(0 : Bits Unit)]
    let M : Matrix Unit Unit Bit := 1
    let U : Matrix (Bits Unit) (Bits Unit) ℂ := 1
    U ∈ unitaryGroup (Bits Unit) ℂ ∧ IsUnit M ∧ fs.length = 1 ∧
      NormalForm U M fs ∧ ¬ ∃ w : List (Gate Unit), tcount w = fs.length ∧ operator w = U := by
  refine ⟨(unitaryGroup _ ℂ).one_mem,isUnit_one,rfl,?_,?_⟩
  · intro x y
    simp [one_apply,exponent]
  · rintro ⟨w,hw,he⟩
    exact one_t_not_identity w hw he

end QatlibQuantumCircuits.DepthOpt12.Phase
