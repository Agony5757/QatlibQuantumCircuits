module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.Priority
public import QatlibQuantumCircuits.Papers.ApproxDiag24.Fallback
public import QatlibQuantumCircuits.Papers.ApproxDiag24.Tour
public import QatlibQuantumCircuits.Papers.ApproxDiag24.Threshold

/-!
# A budget-safe search on one common-target subcube

The zero mask is a sentinel. The first actual row is the input
coordinate of the target. The budget test counts the entire closed
tour and can refuse a proposal before it overshoots.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ApproxDiag24

open BinaryCircuit CnotHoles23
open Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Foundations.PureStateMath

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem same_bit {t : V} {x : Mask V} {p : List (Mask V)} (hx : x t = 1)
    (hc : (x::p).IsChain (StepAt t)) : Compatible t (x::p) := by
  induction p generalizing x with
  | nil => simpa [Compatible] using hx
  | cons y p ih =>
    obtain ⟨hs,hp⟩ := List.isChain_cons_cons.mp hc
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact hx
    · exact ih (hs.keeps.trans hx) hp _ hz

def fits (t : V) (C : ℕ) (p : List (Mask V)) := charge t (atom t) p ≤ C

def procedures (t : V) (C : ℕ) (w : Angles V) (levels : List (ℝ × ℝ)) :=
  Path.choose (Path.Append (StepAt t)) (fits t C) (fun x => 1/2 < w x) (fun _ => w) ::
    levels.map fun e =>
      Path.adjusted (StepAt t) (fits t C) w e.1 (score (Fintype.card V) distance w e.2)

def route (t : V) (C : ℕ) (w : Angles V) (levels : List (ℝ × ℝ)) :=
  Path.rounds (C+1) (procedures t C w levels) [atom t]

theorem route_valid (t : V) (C : ℕ) (w : Angles V) (levels : List (ℝ × ℝ)) :
    let p := route t C w levels
    Path.Valid (StepAt t) p ∧ p.head? = some (atom t) ∧
      Compatible t p ∧ p.length ≤ C+1 ∧ charge t (atom t) p ≤ C := by
  have hp : ∀ f ∈ procedures t C w levels, Path.Progress (StepAt t) (fits t C) f := by
    intro f hf
    rcases List.mem_cons.mp hf with rfl|hf
    · exact Path.choose_progress (Path.append_legal _)
    · obtain ⟨e,_,rfl⟩ := List.mem_map.mp hf
      exact Path.adjusted_progress (fun h => h.symm) _ _ _
  obtain ⟨hv,hc,he,_,hn⟩ := Path.rounds_sound (C+1) _ hp [atom t] (by simp [Path.Valid])
    (by simp [fits,charge]) (by simp)
  refine ⟨hv,he,?_,hn,hc⟩
  obtain ⟨l,hl⟩ := List.head?_eq_some_iff.mp he
  change route t C w levels = atom t :: l at hl
  rw [hl]
  have ht : (route t C w levels).IsChain (StepAt t) := hv.2
  rw [hl] at ht
  exact same_bit (atom_self _) ht

/-- Lookup of a checked rotation word and uniform interpretation on an
arbitrary amplitude vector. The choice of each real maximum is abstract. -/
theorem budget_path {n : ℕ} (t : Fin n) (C : ℕ) (f : Angles (Fin n)) (m c γ : ℝ)
    (levels : List (ℝ × ℝ)) :
    let w := fun i => logistic γ c (magnitude (coefficients f) m i)
    let p := route t C w levels
    let u := guide t (atom t) p
    let S := selectedRows p
    Built S u ∧ (cnotList u).length ≤ C ∧
      (∀ ψ y, Run 1 (circuit (coefficients f) S u) ψ y =
        diag (restrict (coefficients f) S) (encode y) * ψ y) ∧
      error (phase ∘ f) (diag (restrict (coefficients f) S)) ≤
        Real.sqrt (energy (coefficients f) Sᶜ) / 2 := by
  intro w p u S
  obtain ⟨hv,_,hp,_,hc⟩ := route_valid t C w levels
  obtain ⟨hb,he⟩ := guided hp hv.1
  exact ⟨hb,he.le.trans hc,approximation hb f⟩

end QatlibQuantumCircuits.ApproxDiag24
