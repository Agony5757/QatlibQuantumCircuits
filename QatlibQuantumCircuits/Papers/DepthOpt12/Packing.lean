module

public import QatlibQuantumCircuits.Papers.DepthOpt12.PhaseWord
public import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Free
public import QatlibQuantumCircuits.Papers.GraphCnot23.Elimination
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Packing parity functions into distinct wires

A binary map f can occupy k of N wires on a clean input of width n when
dim ker f ≤ N−k. We embed the kernel in the remaining coordinates, extend
that map linearly, then extend the resulting injection to a reversible map
of the whole register. The graph synthesis theorem produces actual CNOTs.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.DepthOpt12.Phase

open Matrix BinaryCircuit Module

variable {V W J : Type*} [Fintype V] [Fintype W] [Fintype J]

omit [Fintype W] in
/-- Any two copies of a finite binary space in the register differ by an
automorphism of the entire register. -/
theorem extend_embedding {a b : Bits V →ₗ[Bit] Bits W}
    (ha : Function.Injective a) (hb : Function.Injective b) :
    ∃ L : Bits W ≃ₗ[Bit] Bits W, ∀ x, L (a x) = b x := by
  let u := LinearEquiv.ofInjective a ha
  let v := LinearEquiv.ofInjective b hb
  obtain ⟨L,hL⟩ := Submodule.exists_linearEquiv_restrict_eq (u.symm.trans v)
  refine ⟨L,fun x => ?_⟩
  have e := hL (u x)
  rw [LinearEquiv.trans_apply,u.symm_apply_apply] at e
  exact e.symm

private def assemble {q : ℕ} (e : J ⊕ Fin q ≃ W) (f : Bits V →ₗ[Bit] Bits J)
    (g : Bits V →ₗ[Bit] Bits (Fin q)) : Bits V →ₗ[Bit] Bits W where
  toFun x w := Sum.elim (f x) (g x) (e.symm w)
  map_add' := by
    intro x y
    funext w
    simp only [map_add,Pi.add_apply]
    cases e.symm w <;> rfl
  map_smul' := by
    intro c x
    funext w
    simp only [map_smul,Pi.smul_apply,RingHom.id_apply]
    cases e.symm w <;> rfl

omit [Fintype V] [Fintype W] [Fintype J] in
private theorem assemble_injective {q : ℕ} (e : J ⊕ Fin q ≃ W)
    (f : Bits V →ₗ[Bit] Bits J) (g : Bits V →ₗ[Bit] Bits (Fin q))
    (hg : Function.Injective (g.comp (LinearMap.ker f).subtype)) :
    Function.Injective (assemble e f g) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro x hx
  have hfx : f x = 0 := by
    funext i
    simpa [assemble] using congrFun hx (e (.inl i))
  have hgx : g x = 0 := by
    funext i
    simpa [assemble] using congrFun hx (e (.inr i))
  let z : LinearMap.ker f := ⟨x,hfx⟩
  have hz : z = 0 := hg (by rw [map_zero]; exact hgx)
  exact congrArg Subtype.val hz

/-- The rank criterion constructs a reversible map with the required values
at distinct output positions, valid for any fixed injective initialization. -/
theorem pack (a : Bits V →ₗ[Bit] Bits W) (ha : Function.Injective a)
    (A : Matrix J V Bit) (h : Fintype.card J + Fintype.card V ≤ Fintype.card W + A.rank) :
    ∃ (L : Bits W ≃ₗ[Bit] Bits W) (t : J ↪ W),
      ∀ x i, L (a x) (t i) = (A *ᵥ x) i := by
  let f := A.mulVecLin
  have hdim := f.finrank_range_add_finrank_ker
  rw [finrank_pi] at hdim
  change A.rank + finrank Bit (LinearMap.ker f) = Fintype.card V at hdim
  let q := Fintype.card W - Fintype.card J
  have hk : finrank Bit (LinearMap.ker f) ≤ finrank Bit (Bits (Fin q)) := by
    rw [finrank_pi,Fintype.card_fin]; unfold q; omega
  obtain ⟨b,hb⟩ := finrank_le_iff_exists_linearMap.mp hk
  obtain ⟨g,hg⟩ := b.exists_extend
  let e : J ⊕ Fin q ≃ W := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_fin]; unfold q; omega)
  have hi := assemble_injective e f g (by rwa [hg])
  obtain ⟨L,hL⟩ := extend_embedding ha hi
  refine ⟨L,⟨fun i => e (.inl i),fun _ _ he => Sum.inl.inj (e.injective he)⟩,?_⟩
  intro x i
  rw [hL]
  change Sum.elim (f x) (g x) (e.symm (e (.inl i))) = _
  rw [e.symm_apply_apply]
  rfl

/-- The rank in this test is precisely the dimension of the row span. -/
theorem span_dimension (A : Matrix J V Bit) :
    A.rank = finrank Bit (Submodule.span Bit (Set.range A.row)) :=
  A.rank_eq_finrank_span_row

variable [DecidableEq W]

/-- Compile any reversible binary map on a finite register to a concrete
word using the connected-graph theorem on the complete graph. -/
theorem cnot_word (L : Bits W ≃ₗ[Bit] Bits W) :
    ∃ w : List (Cnot W), ∀ x, circuitParity w *ᵥ x = L x := by
  let A := LinearMap.toMatrix' L.toLinearMap
  have he (x) : A *ᵥ x = L x := LinearMap.toMatrix'_mulVec _ _
  have inv : IsUnit A := mulVec_injective_iff_isUnit.mp (by
    intro x y h
    rw [he,he] at h
    exact L.injective h)
  obtain ⟨_,w,_,_,_,hw,_⟩ := GraphCnot23.graph_synthesis SimpleGraph.preconnected_top A inv
  exact ⟨w.reverse,by rw [hw]; exact he⟩

/-- Realization of a whole batch by a single CNOT prefix and distinct T sites. -/
theorem pack_word (a : Bits V →ₗ[Bit] Bits W) (ha : Function.Injective a)
    (A : Matrix J V Bit) (h : Fintype.card J + Fintype.card V ≤ Fintype.card W + A.rank) :
    ∃ (w : List (Cnot W)) (t : J ↪ W),
      ∀ x i, (circuitParity w *ᵥ a x) (t i) = (A *ᵥ x) i := by
  obtain ⟨L,t,he⟩ := pack a ha A h
  obtain ⟨w,hw⟩ := cnot_word L
  exact ⟨w,t,fun x i => by rw [hw]; exact he x i⟩

end QatlibQuantumCircuits.DepthOpt12.Phase
