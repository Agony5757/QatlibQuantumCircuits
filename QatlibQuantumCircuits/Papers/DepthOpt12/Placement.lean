module

public import QatlibQuantumCircuits.Papers.DepthOpt12.Diagram

/-!
# Placing a small circuit on any injective choice of wires

Every spectator assignment gives an invariant slice. The result applies to
entangled input amplitudes. Placement preserves legal layers and charges.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.DepthOpt12.Hardware

open Matrix Qatlib.Foundations.PureStateMath Function

variable {V W : Type*} (e : V ↪ W)

def place (g : Instr V) : Instr W :=
  ⟨e g.1,match g.2 with
    | .h => .h | .p => .p | .pd => .pd | .t => .t | .td => .td
    | .cx j => .cx ⟨e j.val,e.injective.ne j.property⟩⟩

theorem place_price (g : Instr V) : price (place e g) = price g := by
  obtain ⟨i,g⟩ := g
  cases g <;> rfl

theorem place_paid (g : Instr V) : paid (place e g) = paid g := by
  obtain ⟨i,g⟩ := g
  cases g <;> rfl

theorem place_bill (u : List (Instr V)) : bill (u.map (place e)) = bill u := by
  induction u with
  | nil => rfl
  | cons g u ih => rw [List.map_cons,bill,bill,place_price,ih]

def placeLayers (ls : Layers V) : Layers W := ls.map (List.map (place e))

theorem place_flat (ls : Layers V) : (placeLayers e ls).flatten = ls.flatten.map (place e) :=
  (List.map_flatten ..).symm

theorem place_tdepth (ls : Layers V) : tdepth (placeLayers e ls) = tdepth ls := by
  induction ls with
  | nil => rfl
  | cons u ls ih =>
    have ha : (u.map (place e)).any paid = u.any paid := by
      simp [List.any_map,Function.comp_def,place_paid]
    change tdepth (u.map (place e) :: placeLayers e ls) = _
    rw [tdepth,tdepth,ha,ih]

/-- Fix all spectator bits of a register, replacing the selected coordinates. -/
def patch (x : Register W) (y : Register V) : Register W := Function.extend e y x

@[simp] theorem patch_apply (x : Register W) (y : Register V) (i : V) :
    patch e x y (e i) = y i := e.injective.extend_apply _ _ _

@[simp] theorem patch_self (x : Register W) : patch e x (x ∘ e) = x := by
  funext j
  by_cases h : ∃ i, e i = j
  · obtain ⟨i,rfl⟩ := h
    exact patch_apply _ _ _ _
  · exact extend_apply' _ _ _ h

theorem place_local (g : Instr V) (x : Register W) (y : Register V) :
    localMat (place e g) (patch e x y) = localMat g y := by
  obtain ⟨i,g⟩ := g
  cases g <;> simp [localMat,place,Op.mat]

variable [DecidableEq V] [DecidableEq W]

theorem patch_update (x : Register W) (y : Register V) (i : V) (b : Bool) :
    Function.update (patch e x y) (e i) b = patch e x (Function.update y i b) := by
  funext j
  by_cases h : ∃ a, e a = j
  · obtain ⟨a,rfl⟩ := h
    simp only [Function.update_apply,EmbeddingLike.apply_eq_iff_eq,patch_apply]
  · rw [Function.update_of_ne (show j ≠ e i from fun h' => h ⟨i,h'.symm⟩)]
    exact (extend_apply' _ x _ h).trans (extend_apply' _ x _ h).symm

theorem place_support (g : Instr V) : footprint (place e g) = (footprint g).map e := by
  obtain ⟨i,g⟩ := g
  cases g <;> simp [footprint,place]

variable [Fintype V] [Fintype W]

theorem place_legal {ls : Layers V} (h : Legal ls) : Legal (placeLayers e ls) := by
  intro u hu
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hu
  refine ⟨by simpa using (h l hl).1,?_⟩
  rw [List.pairwise_map]
  apply (h l hl).2.imp
  intro a b hd
  change Disjoint (footprint (place e a)) (footprint (place e b))
  rw [place_support,place_support,Finset.disjoint_map]
  exact hd

theorem place_slice (u : List (Instr V)) (ψ : QState (Register W)) (x : Register W)
    (y : Register V) :
    ApplyGate (value (u.map (place e))).val ψ (patch e x y) =
    ApplyGate (value u).val (ψ ∘ patch e x) y := by
  induction u generalizing y with
  | nil => simp [ApplyGate]
  | cons g u ih =>
    rw [List.map_cons,product_cons,product_cons]
    change ApplyGate ((gate _).val * (value _).val) _ _ =
      ApplyGate ((gate _).val * (value _).val) _ _
    rw [applyGate_mul,applyGate_mul,gate_at,gate_at,place_local]
    have ht : (place e g).1 = e g.1 := rfl
    simp only [ht,patch_apply,patch_update,ih]

/-- A local diagram acts identically on every setting of the spectator bits. -/
theorem place_action (u : List (Instr V)) (ψ : QState (Register W)) (x : Register W) :
    ApplyGate (value (u.map (place e))).val ψ x =
    ApplyGate (value u).val (ψ ∘ patch e x) (x ∘ e) := by
  simpa only [patch_self] using place_slice e u ψ x (x ∘ e)

end QatlibQuantumCircuits.DepthOpt12.Hardware
