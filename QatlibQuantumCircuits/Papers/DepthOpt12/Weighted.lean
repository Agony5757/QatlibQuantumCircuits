module

public import QatlibQuantumCircuits.Papers.DepthOpt12.LayerSearch
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Positive charges give a bound for weighted optimization

No monotonicity of the minima at successive exact depths is used. Remove
identities and charge a positive lower bound to every remaining primitive.
All competitors within a given feasible budget then have representatives in
one finite list, regardless of any parallel scheduling.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.DepthOpt12.Device

open scoped Classical

variable {A W G : Type*} [Group G] (D : Device A W G) (cost : A → ℝ)

/-- Sum of the individual charges. -/
def charge (w : List A) := (w.map cost).sum

/-- Remove only gates whose whole unitary is the identity. -/
def strip (w : List A) := w.filter (fun a => decide (D.gate a ≠ 1))

theorem strip_value (w : List A) : D.value (D.strip w) = D.value w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    by_cases h : D.gate a = 1
    · simp [strip,h] at ih ⊢; exact ih
    · simp [strip,h] at ih ⊢; exact ih

theorem strip_charge (h : ∀ a, 0 ≤ cost a) (w : List A) :
    charge cost (D.strip w) ≤ charge cost w := by
  induction w with
  | nil => exact le_rfl
  | cons a w ih =>
    by_cases e : D.gate a = 1
    · simp [charge,strip,e] at ih ⊢
      exact ih.trans (le_add_of_nonneg_left (h _))
    · simp [charge,strip,e] at ih ⊢
      exact ih

theorem length_charge {δ : ℝ} (lower : ∀ a, D.gate a ≠ 1 → δ ≤ cost a) (w : List A) :
    (D.strip w).length * δ ≤ charge cost (D.strip w) := by
  have e : ((D.strip w).map fun _ => δ).sum = (D.strip w).length * δ := by
    simp
  rw [← e]
  apply List.sum_le_sum
  intro a ha
  exact lower _ (of_decide_eq_true (List.mem_filter.mp ha).2)

variable [Fintype A]

/-- Existence of a uniform positive charge also when the nonidentity
instruction set is empty. -/
theorem charge_floor (h : ∀ a, D.gate a ≠ 1 → 0 < cost a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a, D.gate a ≠ 1 → δ ≤ cost a := by
  let s := Finset.univ.filter fun a => D.gate a ≠ 1
  by_cases hs : s.Nonempty
  · obtain ⟨a,ha,he⟩ := Finset.exists_min_image s cost hs
    exact ⟨_,h a (Finset.mem_filter.mp ha).2,
      fun b hb => he b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩)⟩
  · exact ⟨1,one_pos,fun a ha => (hs ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩).elim⟩

/-- Finite witness table by length and target action. -/
def competitors (B : ℕ) (U : G) : Finset (List A) :=
  (((List.range (B+1)).flatMap fun k => (Finset.univ : Finset (Fin k → A)).toList.map
    List.ofFn).toFinset).filter (fun w => D.value w = U)

theorem mem_competitors (w : List A) (B : ℕ) (U : G) :
    w ∈ D.competitors B U ↔ w.length ≤ B ∧ D.value w = U := by
  simp only [competitors,Finset.mem_filter,List.mem_toFinset,List.mem_flatMap,List.mem_range,
    List.mem_map,Finset.mem_toList,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨⟨k,hk,f,rfl⟩,e⟩
    exact ⟨by rw [List.length_ofFn];omega,e⟩
  · rintro ⟨h,e⟩
    exact ⟨⟨w.length,by omega,w.get,List.ofFn_get _⟩,e⟩

/-- Theorem of §3.1 with the budget divided by a uniform positive lower
charge. The minimizer is global, even against circuits above the depth cap. -/
theorem minimum_cost (nonneg : ∀ a, 0 ≤ cost a) (pos : ∀ a, D.gate a ≠ 1 → 0 < cost a)
    (seed : List A) :
    ∃ (δ : ℝ) (B : ℕ) (w : List A), 0 < δ ∧
      (∀ a, D.gate a ≠ 1 → δ ≤ cost a) ∧
      (∀ v : List A, charge cost v ≤ charge cost seed → (D.strip v).length ≤ B) ∧
      w ∈ D.competitors B (D.value seed) ∧ D.Depth w B ∧ D.value w = D.value seed ∧
      ∀ v, D.value v = D.value seed → charge cost w ≤ charge cost v := by
  obtain ⟨δ,hδ,hlo⟩ := D.charge_floor cost pos
  obtain ⟨B,hB⟩ := exists_nat_gt (charge cost seed / δ)
  have bound (v : List A) (hv : charge cost v ≤ charge cost seed) : (D.strip v).length ≤ B := by
    have e := (D.length_charge cost hlo v).trans ((D.strip_charge cost nonneg v).trans hv)
    have le := ((le_div_iff₀ hδ).mpr e).trans hB.le
    exact_mod_cast le
  have mem (v : List A) (hv : charge cost v ≤ charge cost seed) (he : D.value v = D.value seed) :
      D.strip v ∈ D.competitors B (D.value seed) :=
    (D.mem_competitors _ _ _).mpr ⟨bound v hv,(D.strip_value v).trans he⟩
  obtain ⟨w,hw,hm⟩ := Finset.exists_min_image _ (charge cost)
    (show (D.competitors B (D.value seed)).Nonempty from ⟨_,mem seed le_rfl rfl⟩)
  obtain ⟨hlen,he⟩ := (D.mem_competitors _ _ _).mp hw
  refine ⟨δ,B,w,hδ,hlo,bound,hw,fun p hp _ => hp.length_le.trans hlen,he,?_⟩
  intro v hv
  by_cases g : charge cost v ≤ charge cost seed
  · exact (hm _ (mem v g hv)).trans (D.strip_charge cost nonneg v)
  · exact (hm _ (mem seed le_rfl rfl)).trans
      ((D.strip_charge cost nonneg seed).trans (le_of_not_ge g))

end QatlibQuantumCircuits.DepthOpt12.Device
