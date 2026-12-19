module

public import QatlibQuantumCircuits.Papers.DepthOpt12.CliffordParts

/-!
# Normalizing a disjoint T layer

Every mixed layer factors as a free Clifford product and simultaneous
positive T gates. Each negative phase contributes a free P† at its own
site. The normalization preserves whether the layer costs a T stage.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.DepthOpt12.Hardware

variable {W : Type*}

def makeT (a : Instr W) : Instr W := ⟨a.1,.t⟩

def positivePart (u : List (Instr W)) := (u.filter paid).map makeT

theorem part_nonempty (u : List (Instr W)) :
    positivePart u ≠ [] ↔ u.any paid = true := by
  simp [positivePart,List.filter_eq_nil_iff,List.any_eq_true]

variable [DecidableEq W]

theorem makeT_wires (a : Instr W) (h : paid a) : footprint (makeT a) = footprint a := by
  obtain ⟨i,g⟩ := a
  cases g <;> first | rfl | contradiction

variable [Fintype W]

theorem part_disjoint {u : List (Instr W)} (h : u.Pairwise (device W).free) :
    (positivePart u).Pairwise (device W).free := by
  rw [positivePart,List.pairwise_map]
  refine (h.filter paid).imp_of_mem ?_
  intro a b ha hb hd
  change Disjoint (footprint (makeT a)) (footprint (makeT b))
  rw [makeT_wires a (List.mem_filter.mp ha).2,makeT_wires b (List.mem_filter.mp hb).2]
  exact hd

private theorem commute_all (a : Instr W) (u : List (Instr W))
    (h : ∀ b ∈ u, (device W).free a b) : Commute (gate a) (value u) := by
  apply Commute.list_prod_right
  intro g hg
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hg
  exact disjoint_commute _ _ (h b hb)

private theorem paid_factor {a : Instr W} (h : paid a) :
    ∃ c ∈ clifford W, gate a = c * gate (makeT a) := by
  obtain ⟨i,g⟩ := a
  cases g with
  | t => exact ⟨1,(clifford W).one_mem,(one_mul _).symm⟩
  | td => exact ⟨_,free_gate (g:=⟨i,.pd⟩) rfl,t_negative i⟩
  | _ => contradiction

/-- Absorb the free gates to the left. Full matrix commutation is used only
at the disjoint supports of the original layer. -/
theorem split_layer {u : List (Instr W)} (h : u.Pairwise (device W).free) :
    ∃ c ∈ clifford W, value u = c * value (positivePart u) := by
  induction u with
  | nil => exact ⟨1,(clifford W).one_mem,by simp [positivePart]⟩
  | cons a u ih =>
    obtain ⟨ha,hu⟩ := List.pairwise_cons.mp h
    obtain ⟨c,hc,e⟩ := ih hu
    cases hp : paid a with
    | false =>
      refine ⟨_,(clifford W).mul_mem (free_gate hp) hc,?_⟩
      have eq : positivePart (a::u) = positivePart u := by simp [positivePart,hp]
      rw [eq,product_cons,e,mul_assoc]
    | true =>
      obtain ⟨d,hd,f⟩ := paid_factor hp
      refine ⟨_,(clifford W).mul_mem hc hd,?_⟩
      have eq : positivePart (a::u) = makeT a :: positivePart u := by simp [positivePart,hp]
      have cm := commute_all a (positivePart u) (by
        intro b hb
        obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hb
        obtain ⟨hm,he⟩ := List.mem_filter.mp hg
        change Disjoint (footprint a) (footprint (makeT g))
        rw [makeT_wires g he]
        exact ha g hm)
      rw [eq,product_cons,product_cons,(commute_all a u ha).eq,e,mul_assoc,
        ← cm.eq,f,mul_assoc,mul_assoc]

/-- Every one-layer circuit belongs to its advertised zero or one T-level. -/
theorem layer_grade {u : List (Instr W)} (h : (device W).Layer u) :
    value u ∈ TLevels.level (clifford W) (positives W) (if u.any paid then 1 else 0) := by
  obtain ⟨c,hc,e⟩ := split_layer h.2
  split
  next h1 =>
    have ht : value (positivePart u) ∈ positives W := by
      refine ⟨_,⟨(part_nonempty u).mpr h1,part_disjoint h.2⟩,?_,rfl⟩
      intro g hg
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hg
      rfl
    exact ⟨_,hc,_,ht,1,(clifford W).one_mem,by rw [mul_one,e]⟩
  next h0 =>
    have hn : positivePart u = [] := by_contra fun g => h0 ((part_nonempty u).mp g)
    rw [e,hn,product_nil,mul_one]
    exact hc

end QatlibQuantumCircuits.DepthOpt12.Hardware
