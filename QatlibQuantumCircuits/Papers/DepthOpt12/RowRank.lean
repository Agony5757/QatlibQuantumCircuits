module

public import QatlibQuantumCircuits.Papers.DepthOpt12.Packing

/-!
# Why the rank test is necessary for a fixed batch

On the kernel of the requested parities, only the unused output wires can
distinguish inputs. This gives the converse to the packing construction for
the fixed, multiplicity-sensitive family of parities.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.DepthOpt12.Phase

open Matrix Module

variable {V W J : Type*} [Fintype V] [Fintype W] [Fintype J]

/-- An injective map whose designated coordinates are the rows of A has
enough unused outputs to encode the entire kernel. -/
theorem packing_necessary (A : Matrix J V Bit) (t : J ↪ W) (b : Bits V →ₗ[Bit] Bits W)
    (hb : Function.Injective b) (e : ∀ x i, b x (t i) = (A *ᵥ x) i) :
    Fintype.card J + Fintype.card V ≤ Fintype.card W + A.rank := by
  classical
  let s := Set.range t
  let f := A.mulVecLin
  let g : LinearMap.ker f →ₗ[Bit] Bits (↥sᶜ) :=
    { toFun := fun x i => b x.val i.val
      map_add' := by intro x y; funext i; simp
      map_smul' := by intro c x; funext i; simp }
  have hg : Function.Injective g := by
    intro x y he
    apply Subtype.ext
    apply hb
    funext i
    by_cases hi : i ∈ s
    · obtain ⟨j,rfl⟩ := hi
      have hx : A *ᵥ x.val = 0 := x.property
      have hy : A *ᵥ y.val = 0 := y.property
      rw [e,e,hx,hy]
    · exact congrFun he ⟨i,hi⟩
  have h := LinearMap.finrank_le_finrank_of_injective hg
  have hc : Fintype.card J = Fintype.card (↥s) :=
    Fintype.card_congr (Equiv.ofInjective t t.injective)
  rw [finrank_pi,Fintype.card_compl_set,← hc] at h
  have hk := f.finrank_range_add_finrank_ker
  rw [finrank_pi] at hk
  change A.rank + finrank Bit (LinearMap.ker f) = Fintype.card V at hk
  have := Fintype.card_le_of_embedding t
  omega

/-- Occurrences are indexed by positions, so two equal rows still request
distinct sites. -/
def array (fs : List (Bits V)) : Matrix (Fin fs.length) V Bit := Matrix.of fs.get

/-- Linear span dimension of the parity functions, counted only once per
distinct function for computing rank. -/
def dimension (fs : List (Bits V)) := (array fs).rank

theorem dimension_eq (fs : List (Bits V)) :
    dimension fs = finrank Bit (Submodule.span Bit {f | f ∈ fs}) := by
  rw [dimension,span_dimension]
  have e : Set.range (array fs).row = {f | f ∈ fs} := by
    ext f
    exact List.mem_iff_get.symm
  rw [e]

theorem dimension_pos {fs : List (Bits V)} (hne : fs ≠ []) (hn : ∀ f ∈ fs, f ≠ 0) :
    0 < dimension fs := by
  rw [dimension_eq]
  apply Nat.pos_of_ne_zero
  intro hz
  have e := Submodule.finrank_eq_zero.mp hz
  obtain ⟨f,hf⟩ := List.exists_mem_of_ne_nil fs hne
  apply hn f hf
  have h : f ∈ Submodule.span Bit {g | g ∈ fs} := Submodule.subset_span hf
  rwa [e,Submodule.mem_bot] at h

/-- Capacity for the given register size. -/
def Fits (W : Type*) [Fintype W] (fs : List (Bits V)) :=
  fs.length + Fintype.card V ≤ Fintype.card W + dimension fs

/-- In particular one nonzero data parity can be packed in addition to all
the available clean bits, regardless of linear dependences. -/
theorem fits_succ {m : ℕ} {fs : List (Bits V)} (hc : Fintype.card W = Fintype.card V + m)
    (hn : ∀ f ∈ fs, f ≠ 0) (hl : fs.length ≤ m+1) : Fits W fs := by
  unfold Fits
  by_cases he : fs = []
  · rw [he,List.length_nil]
    omega
  have := dimension_pos he hn
  omega

end QatlibQuantumCircuits.DepthOpt12.Phase
