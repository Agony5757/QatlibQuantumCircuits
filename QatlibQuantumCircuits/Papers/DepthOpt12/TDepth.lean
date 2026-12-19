module

public import QatlibQuantumCircuits.Papers.DepthOpt12.NormalForm
public import QatlibQuantumCircuits.Papers.DepthOpt12.CleanColumns

/-!
# The clean-ancilla T-depth bound

The proof of Theorem 2 needs only the forward implication of Lemma 2.
In particular it starts with the nonzero forms of the actual input word.
The output schedule implements the whole operator on the clean input space,
including arbitrary superpositions and exact restoration of all m ancillae.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.DepthOpt12.Phase

open Matrix BinaryCircuit
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.CircuitLang.QueryWords

variable {V W : Type}

/-- Set every ancillary bit to zero. -/
def init (V : Type) (m : ℕ) : Bits V →ₗ[Bit] Bits (V ⊕ Fin m) where
  toFun x := Sum.elim x (fun _ => 0)
  map_add' := by intro x y; funext i; cases i <;> simp
  map_smul' := by intro c x; funext i; cases i <;> simp

theorem init_inj (m : ℕ) : Function.Injective (init V m) := by
  intro x y e
  exact funext fun i => congrFun e (Sum.inl i)

variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Lift an exact phase-and-label equality to the clean column identity. -/
theorem columns (a : Bits V → Bits W) (ha : Function.Injective a)
    (w : List (Gate V)) (v : List (Gate W))
    (h : ∀ x, act v (a x) = (a (act w x).1,(act w x).2)) :
    operator v * embedColumns a = embedColumns a * operator w := by
  ext y x
  rw [insert_cols,entry,h]
  by_cases hy : y ∈ Set.range a
  · obtain ⟨z,rfl⟩ := hy
    rw [insert_rows ha,entry]
    simp only [ha.eq_iff]
  · have ne (i : Bits V) : y ≠ a i := fun he => hy ⟨_,he.symm⟩
    rw [insert_off ne]
    simp only [ite_eq_right (ne _)]

/-- The matrix equality gives the Qatlib run equation for every input vector. -/
theorem run_columns (a : Bits V → Bits W) (w : List (Gate V)) (v : List (Gate W))
    (h : operator v * embedColumns a = embedColumns a * operator w) (ψ : QState (Bits V)) :
    Run 1 (compile v) (embedColumns a *ᵥ ψ) =
      embedColumns a *ᵥ Run 1 (compile w) ψ := by
  rw [run_denote,run_denote,ApplyGate,ApplyGate,mulVec_mulVec,mulVec_mulVec]
  exact congrArg (fun A : Matrix (Bits W) (Bits V) ℂ => A *ᵥ ψ) h

/-- Synthesis using *any* admissible partition of the original phase terms. -/
theorem implement_partition (w : List (Gate V)) (m : ℕ)
    (bs : List (List (Bits V))) (hp : Partition (V ⊕ Fin m) (forms w) bs) :
    ∃ p : Schedule (V ⊕ Fin m), p.depth = bs.length ∧ tcount p.word = tcount w ∧
      operator p.word * embedColumns (init V m) = embedColumns (init V m) * operator w := by
  obtain ⟨p,hd,hc,he⟩ := schedule_partition (init V m) (init_inj m) hp (parity_unit (linear w))
  refine ⟨p,hd,hc.trans (forms_length w),columns _ (init_inj _) w p.word ?_⟩
  intro x
  rw [normal w]
  exact he x

/-- A minimum number of batches under the fixed-family rank test. No
optimality over different phase representations is needed or implied. -/
theorem minimum_partition (w : List (Gate V)) (m : ℕ) :
    ∃ (bs : List (List (Bits V))) (p : Schedule (V ⊕ Fin m)),
      Partition (V ⊕ Fin m) (forms w) bs ∧ p.depth = bs.length ∧
      p.depth ≤ stages (tcount w) m ∧ tcount p.word = tcount w ∧
      (∀ cs, Partition (V ⊕ Fin m) (forms w) cs → bs.length ≤ cs.length) ∧
      operator p.word * embedColumns (init V m) = embedColumns (init V m) * operator w := by
  have h : Fintype.card (V ⊕ Fin m) = Fintype.card V + m := by simp
  obtain ⟨bs,hb,hl,hg⟩ := least_partition h (forms_nonzero w)
  obtain ⟨p,hd,hc,he⟩ := implement_partition w m bs hb
  rw [forms_length] at hl
  exact ⟨bs,p,hb,hd,hd.le.trans hl,hc,hg,he⟩

/-- Theorem 2. The number of T stages is at most ⌈k/(m+1)⌉, including
k = 0 and m = 0. The generated circuit uses exactly the original number
of T gates, has no oracle queries and restores the full clean register. -/
theorem t_depth_bound (w : List (Gate V)) (m : ℕ) :
    ∃ p : Schedule (V ⊕ Fin m), p.depth ≤ (tcount w + m)/(m+1) ∧
      tcount p.word = tcount w ∧ IsUnitaryCircuit (compile p.word) ∧
      QueryCount (compile p.word) = 0 ∧
      ∀ ψ : QState (Bits V), Run 1 (compile p.word) (embedColumns (init V m) *ᵥ ψ) =
        embedColumns (init V m) *ᵥ Run 1 (compile w) ψ := by
  obtain ⟨_,p,_,_,hd,hc,_,he⟩ := minimum_partition w m
  obtain ⟨hu,hq,_⟩ := compiled p.word
  exact ⟨p,hd,hc,hu,hq,run_columns _ _ _ he⟩

end QatlibQuantumCircuits.DepthOpt12.Phase
