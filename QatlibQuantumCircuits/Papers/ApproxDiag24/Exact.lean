module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.GrayCircuit
public import Mathlib.Data.List.FinRange

/-!
# An ancilla-free exact baseline and its full resource count

The last control-free subcube needs no CNOT. The explicit scalar counts
as a separate one-qubit gate on any nonempty register.
-/

@[expose] public section

namespace QatlibQuantumCircuits.ApproxDiag24

open BinaryCircuit CnotHoles23
open Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Foundations.PureStateMath

def grayWord (n : ℕ) := allRows (List.finRange n)

theorem gray_count (n : ℕ) : (grayWord n).length = 2^n - 2 := by
  rw [grayWord,all_length (List.nodup_finRange n),List.length_finRange]

theorem gray_ready {n : ℕ} (S : Finset (Mask (Fin n))) : Ready S (grayWord n) :=
  ⟨all_closed (List.nodup_finRange n),fun _ _ hn =>
    all_visit (List.nodup_finRange n) (fun i hi => False.elim (hi (List.mem_finRange i))) hn⟩

theorem full_width (n : ℕ) : Fintype.card (Mask (Fin n)) = 2^n := by
  rw [mask_card,Fintype.card_fin]

@[simp] theorem full_spectrum {V : Type*} [Fintype V] [DecidableEq V] (a : Angles V) :
    restrict a Finset.univ = a := by funext i; simp [restrict]

theorem exact_synthesis (n : ℕ) :
    ∃ w : Template n, (cnotList w).length = 2^n - 2 ∧ Built Finset.univ w ∧
      ∀ f : Angles (Fin n), IsUnitaryCircuit (circuit (coefficients f) Finset.univ w) ∧
        QueryCount (circuit (coefficients f) Finset.univ w) = 0 ∧
        GateCount (circuit (coefficients f) Finset.univ w) = (2^n-2)+2^n ∧
        ∀ ψ y, Run 1 (circuit (coefficients f) Finset.univ w) ψ y =
          phase (f (encode y)) * ψ y := by
  obtain ⟨w,he,hb⟩ := build (gray_ready (n := n) Finset.univ)
  have hm := (congrArg List.length he).trans (gray_count n)
  refine ⟨w,hm,hb,fun f => ?_⟩
  obtain ⟨hu,hq,hg,hr⟩ := hb.2 (coefficients f)
  rw [hm,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,full_width] at hg
  refine ⟨hu,hq,?_,?_⟩
  · have hn : (0:ℕ) < 2^n := by positivity
    omega
  · simpa only [full_spectrum,correct_diag,Function.comp_apply] using hr

theorem below_baseline (n : ℕ) :
    (grayWord n).length < 2^n ∧ (0 < n → (grayWord n).length + 2 = 2^n) := by
  rw [gray_count]
  have hn : (0:ℕ) < 2^n := by positivity
  constructor
  · omega
  · intro h
    have : n < 2^n := Nat.lt_two_pow_self
    omega

end QatlibQuantumCircuits.ApproxDiag24
