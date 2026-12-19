module

public import QatlibQuantumCircuits.Papers.DepthOpt12.CliffordParts
public import Mathlib.Data.Fintype.Perm

/-!
# Exact symmetries of layer search

Relabelling permutes both indices of the full operator. The support map
is functorial, so each layer is translated literally. Inversion reverses
the layer order and takes the inverse of each physical instruction.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.DepthOpt12.Hardware

open Matrix ExactCT14.CT

variable {W : Type*}

/-- Old labels read at the new positions. -/
def pull (p : Equiv.Perm W) : Equiv.Perm (Register W) :=
  p.symm.arrowCongr (Equiv.refl Bool)

@[simp] theorem pull_apply (p : Equiv.Perm W) (x : Register W) (i : W) :
    pull p x i = x (p i) := rfl

/-- Permute targets and controls without changing any gate kinds. -/
def rename (p : Equiv.Perm W) (g : Instr W) : Instr W :=
  ⟨p g.1,match g.2 with
    | .h => .h | .p => .p | .pd => .pd | .t => .t | .td => .td
    | .cx j => .cx ⟨p j.val,p.injective.ne j.property⟩⟩

theorem rename_target (p : Equiv.Perm W) (g : Instr W) : (rename p g).1 = p g.1 := rfl

theorem rename_local (p : Equiv.Perm W) (g : Instr W) (x : Register W) :
    localMat (rename p g) x = localMat g (pull p x) := by
  obtain ⟨i,g⟩ := g
  cases g <;> rfl

variable [DecidableEq W]

theorem rename_wires (p : Equiv.Perm W) (g : Instr W) :
    footprint (rename p g) = (footprint g).map p.toEmbedding := by
  obtain ⟨i,g⟩ := g
  cases g <;> simp [footprint,rename]

theorem pull_update (p : Equiv.Perm W) (i : W) (x : Register W) (b : Bool) :
    pull p (Function.update x (p i) b) = Function.update (pull p x) i b := by
  funext j
  simp only [pull_apply,Function.update_apply,p.injective.eq_iff]

variable [Fintype W]

/-- Simultaneous reindexing is a homomorphism on unitaries. -/
def relabel (p : Equiv.Perm W) : Space W →* Space W where
  toFun U := ⟨U.val.submatrix (pull p) (pull p),submatrix_equiv_mem_unitary.mpr U.property⟩
  map_one' := Subtype.ext (submatrix_one_equiv _)
  map_mul' U V := Subtype.ext (submatrix_mul_equiv U.val V.val (pull p) (pull p) (pull p)).symm

theorem relabel_symm (p : Equiv.Perm W) (U : Space W) :
    relabel p.symm (relabel p U) = U := by
  have e (x : Register W) : pull p (pull p.symm x) = x := by funext i; simp
  apply Subtype.ext
  ext x y
  change U.val (pull p (pull p.symm x)) (pull p (pull p.symm y)) = _
  rw [e,e]

/-- The reindexed primitive agrees entrywise with the relabelled matrix. -/
theorem rename_gate (p : Equiv.Perm W) (g : Instr W) :
    gate (rename p g) = relabel p (gate g) := by
  apply Subtype.ext
  ext x y
  change ((target (p g.1)).lift (localMat (rename p g))) x y =
    ((target g.1).lift (localMat g)) (pull p x) (pull p y)
  rw [Wire.entry,Wire.entry,rename_local]
  have e : (Function.update x (p g.1) (y (p g.1)) = y) ↔
      Function.update (pull p x) g.1 (pull p y g.1) = pull p y := by
    rw [← pull_update, (pull p).injective.eq_iff]
    rfl
  simp only [target,pull_apply] at *
  exact if_congr e rfl rfl

theorem rename_layer (p : Equiv.Perm W) {w : List (Instr W)} (h : (device W).Layer w) :
    (device W).Layer (w.map (rename p)) := by
  refine ⟨by simpa using h.1,?_⟩
  rw [List.pairwise_map]
  apply h.2.imp
  intro a b hd
  change Disjoint (footprint (rename p a)) (footprint (rename p b))
  rw [rename_wires,rename_wires,Finset.disjoint_map]
  exact hd

theorem rename_value (p : Equiv.Perm W) (w : List (Instr W)) :
    value (w.map (rename p)) = relabel p (value w) := by
  induction w with
  | nil => simp
  | cons g w ih => rw [List.map_cons,product_cons,product_cons,rename_gate,ih,map_mul]

private theorem relabel_depth (p : Equiv.Perm W) {d : ℕ} {U : Space W}
    (h : U ∈ depthSet (allowed (device W).catalogue) d) :
    relabel p U ∈ depthSet (allowed (device W).catalogue) d := by
  obtain ⟨w,hw,hm,rfl⟩ := h
  refine ⟨w.map (relabel p),by rw [List.length_map,hw],?_,(map_list_prod _ _).symm⟩
  intro g hg
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hg
  obtain ⟨v,hv,rfl⟩ := ((device W).catalogue_ok _).mp (hm u hu)
  exact ((device W).catalogue_ok _).mpr ⟨_,rename_layer p hv,rename_value p v⟩

/-- Exact layer depths, and hence their minima, survive both symmetries. -/
theorem symmetry_depth (p : Equiv.Perm W) (d : ℕ) (U : Space W) :
    let S := allowed (device W).catalogue
    (relabel p U ∈ depthSet S d ↔ U ∈ depthSet S d) ∧
    (U⁻¹ ∈ depthSet S d ↔ U ∈ depthSet S d) := by
  refine ⟨⟨fun h => ?_,relabel_depth p⟩,⟨fun h => ?_,inv_mem_depthSet (closed W)⟩⟩
  · simpa only [relabel_symm] using relabel_depth p.symm h
  · simpa only [inv_inv] using inv_mem_depthSet (closed W) h

/-- The permutation and inversion enumeration has at most twice n factorial
distinct images, with possible stabilizers. -/
theorem orbit_bound (U : Space W) :
    let f := fun p : Bool × Equiv.Perm W => relabel p.2 (if p.1 then U⁻¹ else U)
    Set.ncard (Set.range f) ≤ 2 * (Fintype.card W).factorial := by
  intro f
  classical
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  simpa [Fintype.card_perm] using Fintype.card_range_le f

end QatlibQuantumCircuits.DepthOpt12.Hardware
