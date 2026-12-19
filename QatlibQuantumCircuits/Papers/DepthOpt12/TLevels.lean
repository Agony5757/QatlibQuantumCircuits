module

public import QatlibQuantumCircuits.Papers.DepthOpt12.MeetInMiddle
public import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Nat.Find

/-!
# Meet-in-the-middle by T-depth

The zero level is a subgroup, not a singleton. Each nonzero stage is a
parallel layer of T gates bracketed by free group elements. Only a prefix
product is inverted for matching, so the stage alphabet itself need not
be closed under inversion.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DepthOpt12.TLevels

variable {G : Type*} [Group G] (C : Subgroup G) (T : Set G)

/-- Recurrence of §3.1 with one nonempty T layer per paid step. -/
def level : ℕ → Set G
  | 0 => C
  | d+1 => {U | ∃ c ∈ C, ∃ t ∈ T, ∃ v ∈ level d, c*t*v = U}

/-- Bracketed products in the same order as the source. -/
def alternating (xs : List (G × G)) (z : G) := (xs.map fun p => p.1*p.2).prod * z

theorem enumerate (d : ℕ) (U : G) : U ∈ level C T d ↔
    ∃ (xs : List (G × G)) (z : G), xs.length = d ∧ z ∈ C ∧
      (∀ p ∈ xs, p.1 ∈ C ∧ p.2 ∈ T) ∧ alternating xs z = U := by
  induction d generalizing U with
  | zero =>
    constructor
    · intro h; exact ⟨[],U,rfl,h,by simp,by simp [alternating]⟩
    · rintro ⟨xs,z,e,hz,_,rfl⟩
      have := List.length_eq_zero_iff.mp e
      subst xs
      simpa [level,alternating] using hz
  | succ d ih =>
    constructor
    · rintro ⟨c,hc,t,ht,v,hv,rfl⟩
      obtain ⟨xs,z,hl,hz,hm,rfl⟩ := (ih v).mp hv
      refine ⟨(c,t)::xs,z,by simp [hl],hz,?_,by simp [alternating,mul_assoc]⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl|h
      · exact ⟨hc,ht⟩
      · exact hm p h
    · rintro ⟨xs,z,e,hz,hm,rfl⟩
      cases xs with
      | nil => simp at e
      | cons p xs =>
        obtain ⟨hc,ht⟩ := hm _ List.mem_cons_self
        exact ⟨p.1,hc,p.2,ht,alternating xs z,(ih _).mpr
          ⟨xs,z,by simpa using e,hz,fun b hb => hm b (List.mem_cons_of_mem _ hb),rfl⟩,
          by simp [alternating,mul_assoc]⟩

theorem left_closed {c u : G} {d : ℕ} (hc : c ∈ C) (hu : u ∈ level C T d) :
    c*u ∈ level C T d := by
  cases d with
  | zero => exact C.mul_mem hc hu
  | succ d =>
    obtain ⟨a,ha,t,ht,v,hv,rfl⟩ := hu
    exact ⟨_,C.mul_mem hc ha,t,ht,v,hv,by simp [mul_assoc]⟩

/-- Split arbitrary exact T-depths, with free Clifford products at the seam. -/
theorem product_iff (d e : ℕ) (U : G) : U ∈ level C T (d+e) ↔
    ∃ v ∈ level C T d, ∃ w ∈ level C T e, v*w=U := by
  induction d generalizing U with
  | zero =>
    rw [Nat.zero_add]
    constructor
    · exact fun h => ⟨1,C.one_mem,U,h,one_mul U⟩
    · rintro ⟨v,hv,w,hw,rfl⟩
      exact left_closed C T hv hw
  | succ d ih =>
    rw [Nat.succ_add]
    constructor
    · rintro ⟨c,hc,t,ht,u,hu,rfl⟩
      obtain ⟨v,hv,w,hw,rfl⟩ := (ih _).mp hu
      exact ⟨c*t*v,⟨c,hc,t,ht,v,hv,rfl⟩,w,hw,mul_assoc _ _ _⟩
    · rintro ⟨v,⟨c,hc,t,ht,u,hu,rfl⟩,w,hw,rfl⟩
      exact ⟨c,hc,t,ht,u*w,(ih _).mpr ⟨u,hu,w,hw,rfl⟩,(mul_assoc _ _ _).symm⟩

theorem meet (d : ℕ) (U : G) : U ∈ level C T d ↔
    ∃ v ∈ level C T (d/2), ∃ w ∈ level C T (d-d/2), v⁻¹*U=w := by
  have h := product_iff C T (d/2) (d-d/2) U
  rw [Nat.add_sub_of_le (Nat.div_le_self _ _)] at h
  simp only [h,inv_mul_eq_iff_eq_mul]
  simp only [eq_comm]

/-- Searching successive balanced tests, starting at zero, finds a minimum
whenever the input has a feasible implementation. -/
theorem least_meet (cap : ℕ) (U : G) (h : ∃ d ≤ cap, U ∈ level C T d) :
    ∃ d ≤ cap, (∃ v ∈ level C T (d/2), ∃ w ∈ level C T (d-d/2), v⁻¹*U=w) ∧
      ∀ d', U ∈ level C T d' → d ≤ d' := by
  classical
  obtain ⟨e,he,hU⟩ := h
  have ex : ∃ d, U ∈ level C T d := ⟨_,hU⟩
  exact ⟨Nat.find ex, (Nat.find_min' ex hU).trans he,
    (meet C T _ _).mp (Nat.find_spec ex),fun _ h' => Nat.find_min' ex h'⟩

/-- The initialization must test the free subgroup. If T² is free, the
identity is already free and also produces a paid collision at depth two.
Neither positive branch of the displayed loop can report minimum depth zero. -/
theorem skipped_zero {t : G} (ht : t ∈ T) (hs : t*t ∈ C) :
    (1:G) ∈ level C T 0 ∧ (1:G) ∈ level C T 2 ∧
      ∀ i : ℕ, 1 ≤ i → 2*i-1 ≠ 0 ∧ 2*i ≠ 0 := by
  have h1 : t ∈ level C T 1 :=
    ⟨1,C.one_mem,t,ht,1,C.one_mem,by simp⟩
  have h2 : t⁻¹ ∈ level C T 1 := by
    have e := left_closed C T (C.inv_mem hs) h1
    simpa [mul_assoc] using e
  exact ⟨C.one_mem,(product_iff C T 1 1 _).mpr ⟨t,h1,t⁻¹,h2,mul_inv_cancel _⟩,
    fun i hi => by omega⟩

end QatlibQuantumCircuits.DepthOpt12.TLevels
