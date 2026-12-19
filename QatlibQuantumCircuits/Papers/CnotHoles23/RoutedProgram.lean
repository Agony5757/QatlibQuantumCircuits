module

public import QatlibQuantumCircuits.Papers.CnotHoles23.CombSynth
public import QatlibQuantumCircuits.Papers.CnotHoles23.Composition

/-!
# Routing before choosing the plugs

The existential quantifier for the adjacent circuit precedes the universal
quantifier for the one-qubit matrices. The program has no additional quantum
wires. Its size counts physical CNOTs and the original black boxes separately.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.CnotHoles23

open BinaryCircuit Matrix GraphCnot23 Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

variable {V H K : Type*} {n : ℕ}

theorem cuts_rename (f : H → K) (w : Word V H) :
    cuts (rename f w) = (cuts w).map (Prod.map id f) := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [rename,cuts,renameEvent] at ih ⊢ <;> exact ih

theorem hole_count (w : Word V H) : (cuts (cut w)).length = (cuts w).length := by
  have he := congrArg List.length (cut_names w)
  simpa [names] using he

variable {G : SimpleGraph (Fin n)}

/-- A reversed extraction sequence is a valid scheduled comb, regardless
of the later order of filling holes. -/
theorem routed_comb [Fintype H] [DecidableEq H] (hc : G.Preconnected)
    (w : Word (Fin n) H) (hw : Once w) :
    ∃ v : Word (Fin n) H,
      Reduction G (parity w) v ∧ cuts v = cuts w ∧ Once v ∧ parity v = parity w ∧
      OnEdges G Finset.univ (cnotList v) ∧ (cnotList v).length ≤ budget n (cuts w).length ∧
      (∀ l, l.Perm (names w) → Process (opened v) l (view v ∅)) ∧
      ∀ p : H → Local, play p v = play p w := by
  obtain ⟨v,r,hv,hl⟩ := comb_synth hc w hw
  obtain ⟨he,ho,hg⟩ := r.correct
  have hn : names v = names w := by rw [names,names,hv]
  refine ⟨v,r,hv,ho,he,hg,by simpa using hl,?_,?_⟩
  · intro l h
    rw [← hn] at h
    exact (compose_all ho l h).1
  · exact replace_temporal ho hw (fun h => by rw [hn]) (same_frame 1 hv) he

/-- Repeated original gate labels are allowed. The synthesis has no access
to the matrices plugged at these labels. -/
theorem route (hc : G.Preconnected) (w : Word (Fin n) H) :
    ∃ v : Word (Fin n) H, cuts v = cuts w ∧ OnEdges G Finset.univ (cnotList v) ∧
      (cnotList v).length ≤ 2*n*(n-1) + (cuts w).length*(4*(n-1)) ∧
      (∀ p : H → Local, ∀ ψ, Run 1 (physical p v) ψ = Run 1 (physical p w) ψ) ∧
      ∀ p : H → Local, (∀ h, p h ∈ unitaryGroup F ℂ) →
        IsUnitaryCircuit (physical p v) ∧ QueryCount (physical p v) = 0 ∧
        GateCount (physical p v) = (cnotList v).length + (cuts w).length := by
  obtain ⟨u,_,hu,_,_,hg,hl,_,he⟩ := routed_comb hc (cut w) (cut_once w)
  let f := (names w).get
  have h : cuts (rename f u) = cuts w := by
    rw [cuts_rename,hu,← cuts_rename]
    exact congrArg cuts (reconnect w)
  rw [hole_count] at hl
  refine ⟨rename f u,h,by rw [gates_rename];exact hg,by rw [gates_rename];exact hl,?_,?_⟩
  · intro p ψ
    have eq : play p (rename f u) = play p w := by
      rw [play_rename,he];exact cut_recovers p w
    rw [Qatlib.Concepts.CircuitLang.QueryWords.run_denote,
      Qatlib.Concepts.CircuitLang.QueryWords.run_denote,physical_eq p eq]
  · intro p hp
    rw [← h]
    exact physical_cost p hp _

end QatlibQuantumCircuits.CnotHoles23
