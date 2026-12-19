module

public import QatlibQuantumCircuits.Papers.DepthOpt12.ControlledObstructions
public import QatlibQuantumCircuits.Papers.DepthOpt12.ControlCost

/-!
# Minimum T-depth of the two-wire gates in Figures 4 to 6

Upper bounds are exact including phase. Lower bounds are against all legal
schedules, even those realizing the target up to phase. The clean versions
of two of the gates then give a strict separation.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.DepthOpt12.Figures

open Hardware Check Qatlib.Foundations.PureStateMath ExactCT14 ExactCT14.CT Matrix Complex
open scoped ComplexConjugate

abbrev PairMatrix := Matrix (Reg 2) (Reg 2) ℂ

def LowerT (M : PairMatrix) (n : ℕ) : Prop :=
  ∀ ls : Layers (Fin 2), Legal ls → PhaseEquivalent M (value ls.flatten).val → n ≤ tdepth ls

def MinimumT (M : PairMatrix) (n : ℕ) : Prop :=
  (∃ ls : Layers (Fin 2), Legal ls ∧ tdepth ls = n ∧ (value ls.flatten).val = M) ∧ LowerT M n

theorem lower_two (M : Matrix Bool Bool ℂ) (hd : M.det = I) (hg : Gaussian (control M)) :
    LowerT (control M) 2 := by
  intro ls hl he
  have h := in_level hl
  by_contra! hsmall
  have hcases : tdepth ls = 0 ∨ tdepth ls = 1 := by omega
  rcases hcases with h0|h1
  · rw [h0] at h
    have e := control_clifford_det h he
    rw [hd,I_sq] at e
    norm_num at e
  · rw [h1] at h
    apply one_stage_not_gaussian h
    obtain ⟨z,hz,he⟩ := he
    rw [he]
    exact hg.scale (by intro h; rw [h,mul_zero] at hz; exact zero_ne_one hz)

theorem lower_one (M : PairMatrix) (hg : ¬Gaussian M) : LowerT M 1 := by
  intro ls hl he
  have h := in_level hl
  by_contra! hsmall
  rw [show tdepth ls = 0 by omega] at h
  have g := gaussian_clifford h
  obtain ⟨z,hz,he⟩ := he
  have k := g.scale (show conj z ≠ 0 by intro e; rw [e,zero_mul] at hz; exact zero_ne_one hz)
  rw [he,smul_smul,hz,one_smul] at k
  exact hg k

theorem from_diagram {D : Diagram 2} {d t : ℕ} {b : Bill} {M : PairMatrix}
    (h : D.Verified d t b) (e : matrix D = M) (l : LowerT M t) : MinimumT M t :=
  ⟨⟨D.phases,h.phaseLegal,h.phaseDepth,by rw [h.action];exact e⟩,l⟩

theorem pauli_free {D : Diagram 2} {d : ℕ} {b : Bill} (h : D.Verified d 0 b) :
    MinimumT (matrix D) 0 := from_diagram h rfl (fun _ _ _ => Nat.zero_le _)

theorem paulix_minimum : MinimumT (matrix fig4a) 0 := pauli_free fig4a_checked

theorem pauliy_minimum : MinimumT (control yGate) 0 := fig4b_action ▸ pauli_free fig4b_checked

theorem pauliz_minimum : MinimumT (control zGate) 0 := fig4c_action ▸ pauli_free fig4c_checked

theorem p_minimum : MinimumT (control S) 2 :=
  from_diagram fig5b_checked fig5b_action (lower_two S det_p gaussian_p)

theorem root_minimum : MinimumT (control rootX) 2 :=
  from_diagram fig5c_checked fig5c_action (lower_two rootX rootX_det gaussian_root)

theorem h_minimum : MinimumT (control Hadamard) 1 := by
  have h := Control.prefix_budget.join fig12_checked.budget
  refine ⟨⟨_,h.legal,h.stages,Control.h_exact true⟩,lower_one _ ?_⟩
  intro g
  let a : Reg 2 := ![false,false]
  let b : Reg 2 := ![true,false]
  apply g.no_half (i:=a) (j:=a) (k:=b) (l:=b)
  · simp [a,control]
  · simp [b,control,Hadamard,rTwo]

theorem w_minimum : MinimumT wGate 1 := by
  refine from_diagram fig6_checked fig6_action (lower_one _ ?_)
  intro g
  let a : Reg 2 := ![false,false]
  let b : Reg 2 := ![false,true]
  apply g.no_half (i:=a) (j:=a) (k:=b) (l:=b)
  · simp [a,wGate]
  · simp [b,wGate,Hadamard,rTwo]

/-- Both one-bit-workspace implementations use strictly fewer paid stages
than *any* two-wire realization of the corresponding target. -/
theorem clean_separation :
    ∀ ls : Layers (Fin 2), Legal ls →
      (PhaseEquivalent (control S) (value ls.flatten).val → tdepth fig8a.phases < tdepth ls) ∧
      (PhaseEquivalent (control rootX) (value ls.flatten).val → tdepth fig8b.phases < tdepth ls) := by
  intro ls hl
  rw [fig8a_checked.phaseDepth,fig8b_checked.phaseDepth]
  exact ⟨p_minimum.2 _ hl,root_minimum.2 _ hl⟩

end QatlibQuantumCircuits.DepthOpt12.Figures
