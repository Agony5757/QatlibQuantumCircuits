module

public import QatlibQuantumCircuits.Papers.DepthOpt12.Weighted
public import QatlibQuantumCircuits.Papers.DepthOpt12.OddCap

/-!
# A strictly cheaper circuit at a larger exact depth

On a single wire every nontrivial instruction lies on the same critical
path. Assign cost three to Z and cost one to either phase S or S†. The
minimum for the fixed target Z drops from three to two.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.DepthOpt12

open Matrix Device Qatlib.Foundations.PureStateMath
open scoped Classical

/-- Exact-depth minimum on the single wire. -/
def LeastCharge {G : Type*} [Group G] (L : Set G) (c : G → ℝ) (U : G) (d : ℕ) (z : ℝ) : Prop :=
  (∃ w : List G, w.length = d ∧ (∀ g ∈ w, g ∈ L) ∧ w.prod = U ∧ charge c w = z) ∧
  ∀ w : List G, w.length = d → (∀ g ∈ w, g ∈ L) → w.prod = U → z ≤ charge c w

/-- An inversion-closed, positive-weight example using the actual Boolean
S and Z unitaries. The two least charges go in the opposite order to depth. -/
theorem weight_drop :
    let Z := sLayer * sLayer
    let L := allowed [sLayer,sLayer⁻¹,Z]
    let c : unitaryGroup Bool ℂ → ℝ := fun g => if g=Z then 3 else 1
    Z.val = PauliZ ∧ (∀ g ∈ L, g⁻¹ ∈ L) ∧ (∀ g, 0 < c g) ∧
    LeastCharge L c Z 1 3 ∧ LeastCharge L c Z 2 2 := by
  intro Z L c
  have hz : Z.val = PauliZ := phase_budget.1
  have inv : Z⁻¹ = Z := inv_eq_of_mul_eq_one_left (by
    apply Subtype.ext
    change Z.val * Z.val = 1
    rw [hz,pauliZ_mul_self])
  have ne : sLayer ≠ Z := by
    intro h
    exact phase_budget.2.2.2.1 1 le_rfl ⟨[sLayer],rfl,by simp [allowed],by rw [List.prod_cons,List.prod_nil,mul_one]; exact h⟩
  have hc (g : unitaryGroup Bool ℂ) : 1 ≤ c g := by unfold c; split <;> norm_num
  refine ⟨hz,?_,fun g => lt_of_lt_of_le one_pos (hc g),?_,?_⟩
  · intro g hg
    simp only [L,allowed,Set.mem_ofPred_eq,List.mem_cons,List.not_mem_nil,or_false] at hg ⊢
    rcases hg with rfl|rfl|rfl <;> simp [inv]
  · refine ⟨⟨[Z],rfl,by simp [L,allowed],by simp,by simp [charge,c]⟩,?_⟩
    intro w hw _ he
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp hw
    have h : a = Z := by simpa using he
    simp [charge,c,h]
  · refine ⟨⟨[sLayer,sLayer],rfl,by simp [L,allowed],by simp [Z],?_⟩,?_⟩
    · norm_num [charge,c,ne]
    · intro w hw _ _
      have h := List.sum_le_sum (l:=w) (f:=fun _ => (1:ℝ)) (g:=c) (fun a _ => hc a)
      norm_num [hw,charge] at h ⊢
      exact h

end QatlibQuantumCircuits.DepthOpt12
