module

public import QatlibQuantumCircuits.Papers.DepthOpt12.NormalizeLayer

/-!
# Exact T-depth search with the full Clifford zero level

This connects the alternating recurrence to arbitrary legal layers of the
paper's six gates. It permits a phase and a Clifford gate on disjoint wires
in the same layer. Reconstructing from the recurrence can split off free gates
without increasing the number of non-Clifford stages.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.DepthOpt12.Hardware

variable {W : Type*}

/-- Number of layers containing at least one T or T†. -/
def tdepth : List (List (Instr W)) → ℕ
  | [] => 0
  | u::us => (if u.any paid then 1 else 0) + tdepth us

theorem tdepth_append (ls rs : List (List (Instr W))) :
    tdepth (ls++rs) = tdepth ls + tdepth rs := by
  induction ls with
  | nil => simp [tdepth]
  | cons a l ih => simp only [List.cons_append,tdepth,ih,Nat.add_assoc]

variable [DecidableEq W] [Fintype W]

/-- All the physical stages are nonempty and disjoint. -/
def Legal (ls : List (List (Instr W))) : Prop := ∀ l ∈ ls, (device W).Layer l

theorem legal_append {ls rs : List (List (Instr W))} (hl : Legal ls) (hr : Legal rs) :
    Legal (ls++rs) := fun a ha => (List.mem_append.mp ha).elim (hl a) (hr a)

/-- All physical realizations are captured by the recursively generated sets. -/
theorem in_level {ls : List (List (Instr W))} (hl : Legal ls) :
    value ls.flatten ∈ TLevels.level (clifford W) (positives W) (tdepth ls) := by
  induction ls with
  | nil => exact (clifford W).one_mem
  | cons u ls ih =>
    rw [tdepth,TLevels.product_iff]
    exact ⟨_,layer_grade (hl u List.mem_cons_self),_,
      ih (fun v hv => hl v (List.mem_cons_of_mem _ hv)),(product_append u ls.flatten).symm⟩

private theorem clifford_layers (c : Space W) (h : c ∈ clifford W) :
    ∃ ls, Legal ls ∧ tdepth ls = 0 ∧ value ls.flatten = c := by
  obtain ⟨u,hu,rfl⟩ := h
  have e (w : List (Instr W)) : (w.map (fun a => [a])).flatten = w := by
    induction w with
    | nil => rfl
    | cons g w ih => rw [List.map_cons,List.flatten_cons,ih]; rfl
  refine ⟨u.map (fun a => [a]),?_,?_,by rw [e]⟩
  · intro l hl
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hl
    simp [Device.Layer]
  · induction u with
    | nil => rfl
    | cons a u ih =>
      have ha := hu a List.mem_cons_self
      have he := ih (fun b hb => hu b (List.mem_cons_of_mem _ hb))
      simp [tdepth,ha,he]

private theorem positive_paid {u : List (Instr W)} (h : (device W).Layer u)
    (hu : ∀ g ∈ u, g.2 = .t) : u.any paid := by
  obtain ⟨g,hg⟩ := List.exists_mem_of_ne_nil _ h.1
  apply List.any_eq_true.mpr
  exact ⟨g,hg,by rw [paid,hu g hg]⟩

/-- Conversely, reconstruct an actual sequence of disjoint layers at exactly
the displayed T-depth, with no assumed oracle for free circuits. -/
theorem realize_level {d : ℕ} {U : Space W}
    (h : U ∈ TLevels.level (clifford W) (positives W) d) :
    ∃ ls, Legal ls ∧ tdepth ls = d ∧ value ls.flatten = U := by
  induction d generalizing U with
  | zero => exact clifford_layers U h
  | succ d ih =>
    obtain ⟨c,hc,t,⟨u,hu,hp,rfl⟩,v,hv,rfl⟩ := h
    obtain ⟨cs,hcs,hc',rfl⟩ := clifford_layers c hc
    obtain ⟨ls,hl,hd,rfl⟩ := ih hv
    refine ⟨cs ++ u::ls,legal_append hcs ?_,?_,?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact hu
      · exact hl _ ha
    · rw [tdepth_append,hc',tdepth,ite_eq_left (positive_paid hu hp),Nat.zero_add,Nat.add_comm,hd]
    · rw [List.flatten_append,List.flatten_cons,product_append,product_append,mul_assoc]

/-- Balanced T-depth test directly against legal physical circuits. -/
theorem t_collision (d : ℕ) (U : Space W) :
    (∃ ls, Legal ls ∧ tdepth ls = d ∧ value ls.flatten = U) ↔
      ∃ v ∈ TLevels.level (clifford W) (positives W) (d/2),
      ∃ w ∈ TLevels.level (clifford W) (positives W) (d-d/2), v⁻¹*U=w := by
  rw [← TLevels.meet]
  constructor
  · rintro ⟨ls,hl,rfl,rfl⟩
    exact in_level hl
  · exact realize_level

/-- The zero-inclusive search recovers a minimum among all physical schedules. -/
theorem t_minimum (cap : ℕ) (U : Space W)
    (h : ∃ ls, Legal ls ∧ tdepth ls ≤ cap ∧ value ls.flatten = U) :
    ∃ ls, Legal ls ∧ tdepth ls ≤ cap ∧ value ls.flatten = U ∧
      ∀ vs, Legal vs → value vs.flatten = U → tdepth ls ≤ tdepth vs := by
  obtain ⟨xs,hx,le,rfl⟩ := h
  obtain ⟨k,hk,hit,hmin⟩ := TLevels.least_meet (clifford W) (positives W) cap _
    ⟨_,le,in_level hx⟩
  obtain ⟨ls,hl,hd,he⟩ := (t_collision _ _).mpr hit
  exact ⟨ls,hl,hd.le.trans hk,he,fun vs hv hv' =>
    hd.le.trans (hmin _ (hv' ▸ in_level hv))⟩

end QatlibQuantumCircuits.DepthOpt12.Hardware
