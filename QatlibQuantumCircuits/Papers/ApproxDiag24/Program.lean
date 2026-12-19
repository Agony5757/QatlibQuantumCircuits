module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.AngleConvention
public import QatlibQuantumCircuits.Papers.ApproxDiag24.Omitted

/-!
# Compiling a selected spectrum

A zero parity is constant and cannot occur on an invertible data row.
We charge it explicitly as a scalar gate. All other terms use symmetric
single-wire rotations and the certified chronological CNOT word.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ApproxDiag24

open BinaryCircuit CnotHoles23 Matrix
open Qatlib.Foundations.QueryWordCore.Circuit Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CircuitLang.QueryWords

variable {V : Type*} [Fintype V] [DecidableEq V]

def job (S : Finset (Mask V)) : Hopps25.Job V (Mask V) :=
  ⟨⊤,1,1,Hopps25.table id (S.erase 0).toList⟩

def angle (a : Angles V) (s : Mask V) := turns (a s)
def offset (a : Angles V) (s : Mask V) := -(angle a s/2)

def dc (a : Angles V) (S : Finset (Mask V)) := if 0 ∈ S then a 0 else 0

theorem constant_part (a : Angles V) (S : Finset (Mask V)) (x : Mask V) :
    series (restrict a S) x = dc a S + series (restrict a (S.erase 0)) x := by
  rw [selected,selected]
  by_cases h : 0 ∈ S
  · rw [← Finset.add_sum_erase S (fun i => a i * chi i x) h]
    simp [dc,h]
  · simp [dc,h]

theorem placed_phase (a : Angles V) (S : Finset (Mask V)) (x : Mask V) :
    Hopps25.cis (Hopps25.phaseSum (offset a) (angle a) (job S).terms x) =
      phase (series (restrict a (S.erase 0)) x) := by
  rw [cis_phase,selected]
  congr 1
  simp only [Hopps25.phaseSum,job,Hopps25.table,Hopps25.evalTerms,Hopps25.weight,
    List.map_map,Function.comp_def,id_eq]
  rw [← List.sum_toFinset _ (Finset.nodup_toList _),← List.sum_toFinset _ (Finset.nodup_toList _),
    Finset.toList_toFinset,← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun s _ => sign_rule (a s) (s ⬝ᵥ x))

variable {n : ℕ}

abbrev Template (n : ℕ) := Word (Fin n) (Mask (Fin n))

def scalar (n : ℕ) (v : ℝ) : Matrix (Reg n) (Reg n) ℂ := diagonal fun _ => phase v

theorem scalar_unitary (v : ℝ) : scalar n v ∈ unitaryGroup (Reg n) ℂ := by
  rw [scalar,diagonal_mem_unitary,Pi.mem_unitary_iff]
  intro i
  rw [Unitary.mem_iff]
  simp [Complex.mul_conj,Complex.normSq_eq_norm_sq,mul_comm]

def circuit (a : Angles (Fin n)) (S : Finset (Mask (Fin n))) (w : Template n) :=
  Step.gate (scalar n (dc a S)) :: Hopps25.program w (offset a) (angle a)

theorem execute {S : Finset (Mask (Fin n))} {w : Template n} (hw : (job S).Realizes w)
    (a : Angles (Fin n)) (ψ : QState (Reg n)) (y : Reg n) :
    Run 1 (circuit a S w) ψ y = diag (restrict a S) (encode y) * ψ y := by
  rw [circuit,run_gate]
  have h := hw.action rfl (offset a) (angle a) (ApplyGate (scalar n (dc a S)) ψ) (encode y)
  rw [placed_phase,show (job S).goal = 1 from rfl,one_mulVec,decode_encode] at h
  rw [h,diag,Function.comp_apply,constant_part a S,phase_add]
  change _ * (Matrix.diagonal _ *ᵥ ψ) y = _
  rw [Matrix.mulVec_diagonal]
  ring

theorem circuit_cost {S : Finset (Mask (Fin n))} {w : Template n} (hw : (job S).Realizes w)
    (a : Angles (Fin n)) : IsUnitaryCircuit (circuit a S w) ∧ QueryCount (circuit a S w) = 0 ∧
      GateCount (circuit a S w) = (cnotList w).length + (S.erase 0).card + 1 := by
  obtain ⟨hu,hq,hg⟩ := hw.cost (offset a) (angle a)
  rw [circuit,isUnitaryCircuit_gate,queryCount_gate,gateCount_gate,hg]
  exact ⟨⟨scalar_unitary _,hu⟩,hq,by simp [job,Hopps25.table]⟩

end QatlibQuantumCircuits.ApproxDiag24
