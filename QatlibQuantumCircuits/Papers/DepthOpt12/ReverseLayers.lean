module

public import QatlibQuantumCircuits.Papers.DepthOpt12.Placement

/-!
# Reversing a scheduled circuit

Inverting a word preserves the four physical charges and the T-depth of
its schedule. This permits reuse of clean controlled gates for P† and T†.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.DepthOpt12.Hardware

variable {W : Type*}

theorem price_inverse (g : Instr W) : price (inverse g) = price g := by
  obtain ⟨i,g⟩ := g
  cases g <;> rfl

theorem bill_dagger (w : List (Instr W)) : bill (dagger w) = bill w := by
  rw [dagger,bill_perm (List.reverse_perm _)]
  induction w with
  | nil => rfl
  | cons g w ih => rw [List.map_cons,bill,bill,price_inverse,ih]

def backwards (ls : Layers W) : Layers W := (ls.map dagger).reverse

theorem backwards_flat (ls : Layers W) : (backwards ls).flatten = dagger ls.flatten := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    rw [backwards,List.map_cons,List.reverse_cons]
    change (backwards ls ++ [dagger a]).flatten = _
    rw [List.flatten_append,ih,List.flatten_cons,List.flatten_cons,List.flatten_nil,
      List.append_nil,dagger,dagger,dagger,List.map_append,List.reverse_append]

theorem backwards_tdepth (ls : Layers W) : tdepth (backwards ls) = tdepth ls := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    rw [backwards,List.map_cons,List.reverse_cons]
    change tdepth (backwards ls ++ [dagger a]) = _
    have h : (dagger a).any paid = a.any paid := by
      simp [dagger,List.any_map,Function.comp_def,paid_dagger]
    rw [tdepth_append,ih,tdepth,tdepth,h,tdepth,Nat.add_zero,Nat.add_comm]

variable [DecidableEq W] [Fintype W]

theorem backwards_legal {ls : Layers W} (hl : Legal ls) : Legal (backwards ls) := by
  intro a ha
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ha)
  exact dagger_layer (hl v hv)

/-- Resource certificate, independent of the semantic proof. -/
structure Budget (ls : Layers W) (b : Bill) (d : ℕ) : Prop where
  legal : Legal ls
  cost : bill ls.flatten = b
  stages : tdepth ls = d

variable {ls rs : Layers W} {b c : Bill} {d t : ℕ}

theorem Budget.join (hl : Budget ls b d) (hr : Budget rs c t) :
    Budget (ls++rs) (b.plus c) (d+t) := by
  refine ⟨legal_append hl.legal hr.legal,?_,?_⟩
  · rw [List.flatten_append,bill_append,hl.cost,hr.cost]
  · rw [tdepth_append,hl.stages,hr.stages]

theorem Budget.back (hl : Budget ls b d) : Budget (backwards ls) b d :=
  ⟨backwards_legal hl.legal,by rw [backwards_flat,bill_dagger,hl.cost],
    by rw [backwards_tdepth,hl.stages]⟩

theorem Budget.embed {Y : Type*} [DecidableEq Y] [Fintype Y] (hl : Budget ls b d) (e : W ↪ Y) :
    Budget (placeLayers e ls) b d :=
  ⟨place_legal e hl.legal,by rw [place_flat,place_bill,hl.cost],
    by rw [place_tdepth,hl.stages]⟩

theorem Diagram.Verified.budget {n m : ℕ} {D : Diagram n} (h : D.Verified m d b) :
    Budget D.phases b d := ⟨h.phaseLegal,h.cost_both,h.phaseDepth⟩

end QatlibQuantumCircuits.DepthOpt12.Hardware
