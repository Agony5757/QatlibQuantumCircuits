module

public import QatlibQuantumCircuits.Papers.DepthOpt12.RowRank
public import Mathlib.Data.List.FinRange

/-!
# Certified parallel T rounds

The front CNOT word realizes the selected parity values. All its T sites
are distinct. Reversing the CNOTs restores every wire while preserving the
accumulated phase. A final CNOT-only word can then change the output label.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.DepthOpt12.Phase

open Matrix BinaryCircuit

/-- One legal T stage between a CNOT word and its exact inverse. -/
structure Round (W : Type*) where
  prefixGates : List (Cnot W)
  sites : List W
  distinct : sites.Nodup

variable {V W : Type*}

def Round.word (r : Round W) :=
  network r.prefixGates ++ parallel r.sites ++ network r.prefixGates.reverse

@[simp] theorem Round.count (r : Round W) : tcount r.word = r.sites.length := by
  simp [word,tcount_append]

/-- A schedule is interpreted as these actual chronological primitives. -/
def flatten (rs : List (Round W)) := rs.flatMap Round.word

@[simp] theorem count_flatten (rs : List (Round W)) :
    tcount (flatten rs) = (rs.map fun r => r.sites.length).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change tcount (r.word ++ flatten rs) = _
    rw [tcount_append,Round.count,ih,List.map_cons,List.sum_cons]

variable [Fintype W] [DecidableEq W]

theorem Round.act_word (r : Round W) (x : Bits W) :
    act r.word x =
      (x,(r.sites.map fun i => ((circuitParity r.prefixGates *ᵥ x) i).val).sum) := by
  simp only [word,act_append,act_network,act_parallel,Nat.zero_add,Nat.add_zero,
    mulVec_mulVec,circuitParity_rev_mul,one_mulVec]

variable [Fintype V]

/-- Exact criterion for exposing the given family on distinct physical wires. -/
theorem fits_iff (a : Bits V →ₗ[Bit] Bits W) (ha : Function.Injective a) (fs : List (Bits V)) :
    Fits W fs ↔ ∃ (w : List (Cnot W)) (t : Fin fs.length ↪ W),
      ∀ x i, (circuitParity w *ᵥ a x) (t i) = fs.get i ⬝ᵥ x := by
  constructor
  · intro hf
    apply pack_word a ha (array fs)
    rw [Fintype.card_fin]; exact hf
  · rintro ⟨w,t,h⟩
    have hb := (mulVec_injective_iff_isUnit.mpr (parity_unit w)).comp ha
    have he := packing_necessary (array fs) t ((circuitParity w).mulVecLin.comp a) hb h
    rw [Fintype.card_fin] at he
    exact he

/-- Realize one rank-feasible list. This retains the input order and multiplicity. -/
theorem one_round (a : Bits V →ₗ[Bit] Bits W) (ha : Function.Injective a)
    {fs : List (Bits V)} (h : Fits W fs) : ∃ r : Round W, r.sites.length = fs.length ∧
      ∀ x, act r.word (a x) = (a x,exponent fs x) := by
  obtain ⟨w,t,he⟩ := (fits_iff a ha fs).mp h
  refine ⟨⟨w,List.ofFn t,List.nodup_ofFn.mpr t.injective⟩,List.length_ofFn,fun x => ?_⟩
  rw [Round.act_word]
  have l : (List.ofFn t).map (fun i => ((circuitParity w *ᵥ a x) i).val) =
      fs.map (fun f => (f ⬝ᵥ x).val) := by
    rw [List.map_ofFn]
    have hs := List.map_ofFn (f:=fs.get) (g:=fun f => (f ⬝ᵥ x).val)
    rw [List.ofFn_get] at hs
    rw [hs]
    congr 1
    funext i
    simp only [Function.comp_apply,he]
  exact congrArg (fun ys : List ℕ => (a x,ys.sum)) l

/-- Each batch contributes one parallel stage and every batch returns the same
clean encoding. No additional workspace is allocated between stages. -/
theorem batches (a : Bits V →ₗ[Bit] Bits W) (ha : Function.Injective a)
    (bs : List (List (Bits V))) (h : ∀ b ∈ bs, Fits W b) :
    ∃ rs : List (Round W), rs.length = bs.length ∧ tcount (flatten rs) = bs.flatten.length ∧
      ∀ x, act (flatten rs) (a x) = (a x,exponent bs.flatten x) := by
  induction bs with
  | nil => exact ⟨[],rfl,rfl,fun _ => rfl⟩
  | cons b bs ih =>
    obtain ⟨r,hr,he⟩ := one_round a ha (h b List.mem_cons_self)
    obtain ⟨rs,hl,ht,hg⟩ := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
    refine ⟨r::rs,by simp [hl],?_,fun x => ?_⟩
    · change tcount (r.word ++ flatten rs) = _
      rw [tcount_append,r.count,hr,ht,List.flatten_cons,List.length_append]
    · change act (r.word ++ flatten rs) (a x) = _
      rw [act_append,he,List.flatten_cons,exponent_append]
      simp only [hg]

end QatlibQuantumCircuits.DepthOpt12.Phase
