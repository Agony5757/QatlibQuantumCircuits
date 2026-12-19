module

public import QatlibQuantumCircuits.Papers.DepthOpt12.LayerSubsets

/-!
# A negative meet-in-the-middle certificate with projective probes

All-idle padding covers every shorter word, including the empty word.
Any Boolean test that is constant on phase classes and separates the two
tables certifies nonexistence. It need not distinguish any other matrices.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.DepthOpt12.Hardware

open Matrix

variable {W : Type} [DecidableEq W] [Fintype W]

def alphabet (gs : List (Instr W)) := (subsets gs).map value

theorem pad_identity (gs : List (Instr W)) (hg : ∀ g, g ∈ gs) :
    (1 : Space W) ∈ alphabet gs := by
  classical
  apply List.mem_toFinset.mp
  rw [alphabet,padded_layers gs hg]
  exact Finset.mem_insert_self _ _

theorem pad_depth (gs : List (Instr W)) (hg : ∀ g, g ∈ gs)
    {u : List (Instr W)} {d : ℕ} (hd : (device W).Depth u d) :
    value u ∈ depthSet (allowed (alphabet gs)) d := by
  classical
  obtain ⟨ls,hl,hh,_,he⟩ := (device W).schedule hd
  refine ⟨List.replicate (d-ls.length) 1 ++ ls.map value,?_,?_,?_⟩
  · rw [List.length_append,List.length_replicate,List.length_map,Nat.sub_add_cancel hl]
  · intro X hx
    rcases List.mem_append.mp hx with hm|hm
    · obtain ⟨_,rfl⟩ := List.mem_replicate.mp hm
      exact pad_identity gs hg
    · obtain ⟨l,hlm,rfl⟩ := List.mem_map.mp hm
      apply List.mem_toFinset.mp
      rw [alphabet,padded_layers gs hg]
      exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr
        (((device W).catalogue_ok _).mpr ⟨l,hh l hlm,rfl⟩))
  · rw [List.prod_append,List.prod_replicate,one_pow,one_mul]
    exact ((device W).flatten_value ls).symm.trans he.symm

theorem table_entry (gs : List (Instr W)) (d : ℕ) (U : Space W)
    (h : U ∈ depthSet (allowed (alphabet gs)) d) :
    ∃ ls ∈ words (subsets gs) d, value ls.flatten = U := by
  obtain ⟨v,rfl,hm,rfl⟩ := h
  induction v with
  | nil => exact ⟨[],by simp [words],rfl⟩
  | cons g w ih =>
    obtain ⟨ls,hl,he⟩ := ih (fun a ha => hm a (List.mem_cons_of_mem _ ha))
    obtain ⟨l,hg,rfl⟩ := List.mem_map.mp (hm g List.mem_cons_self)
    refine ⟨l::ls,?_,?_⟩
    · rw [List.length_cons,words]
      exact List.mem_flatMap.mpr ⟨l,hg,List.mem_map.mpr ⟨ls,hl,rfl⟩⟩
    · rw [List.flatten_cons,product_append,he,List.prod_cons]

/-- Witness reconstruction for every short word, up to its allowed phase. -/
theorem short_collision (gs : List (Instr W)) (hg : ∀ g, g ∈ gs)
    {u w : List (Instr W)} {a b : ℕ} (hd : (device W).Depth u (a+b))
    (h : PhaseEquivalent (value w).val (value u).val) :
    ∃ l ∈ words (subsets gs) a, ∃ r ∈ words (subsets gs) b,
      PhaseEquivalent (value (dagger l.flatten ++ w)).val (value r.flatten).val := by
  obtain ⟨L,hL,R,hR,e⟩ := (split_iff _ _ _ _).mp (pad_depth gs hg hd)
  obtain ⟨l,hl,rfl⟩ := table_entry _ _ _ hL
  obtain ⟨r,hr,rfl⟩ := table_entry _ _ _ hR
  obtain ⟨z,hz,hu⟩ := h
  refine ⟨l,hl,r,hr,z,hz,?_⟩
  rw [← e,product_append,dagger_value]
  change ((value l.flatten)⁻¹).val * (value u).val =
    z • (((value l.flatten)⁻¹).val * (value w).val)
  rw [hu,Matrix.mul_smul]

/-- A verified Boolean separation rules out every depth through the sum of
the two table radii. -/
theorem excluded (gs : List (Instr W)) (hg : ∀ g, g ∈ gs) (w : List (Instr W)) (a b : ℕ)
    (p : List (Instr W) → Bool)
    (invariant : ∀ l ∈ words (subsets gs) a, ∀ r ∈ words (subsets gs) b,
      PhaseEquivalent (value (dagger l.flatten ++ w)).val (value r.flatten).val →
      p (dagger l.flatten ++ w) = p r.flatten)
    (hl : (words (subsets gs) a).all (fun l => !p (dagger l.flatten ++ w)))
    (hr : (words (subsets gs) b).all (fun r => p r.flatten))
    {u : List (Instr W)} (hu : (device W).Depth u (a+b)) :
    ¬PhaseEquivalent (value w).val (value u).val := by
  intro h
  obtain ⟨l,h₁,r,h₂,e⟩ := short_collision gs hg hu h
  have eq := List.all_eq_true.mp hl l h₁
  rw [invariant l h₁ r h₂ e,List.all_eq_true.mp hr r h₂] at eq
  contradiction

end QatlibQuantumCircuits.DepthOpt12.Hardware
