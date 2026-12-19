module

public import QatlibQuantumCircuits.Papers.DepthOpt12.StageSearch

/-!
# Two schedules of the same physical gates

Equality of every per-wire gate trace implies equality of the products.
The proof takes the first gate on one side and commutes its matching
occurrence past disjoint gates on the other side. Thus a shorter ordinary
schedule and a smaller T-depth schedule can share one exact column check.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DepthOpt12.Hardware

variable {W : Type*} [DecidableEq W]

/-- Occurrences on one wire, preserving multiplicities and order. -/
def traceWire (i : W) (w : List (Instr W)) :=
  w.filter fun g => decide (i ∈ footprint g)

/-- Two instruction lists display the same gate history on every wire. -/
def SameTraces (u v : List (Instr W)) : Prop := ∀ i, traceWire i u = traceWire i v

theorem trace_head (g : Instr W) (w : List (Instr W)) (i : W) (h : i ∈ footprint g) :
    traceWire i (g::w) = g::traceWire i w := by simp [traceWire,h]

theorem trace_skip (g : Instr W) (w : List (Instr W)) (i : W) (h : i ∉ footprint g) :
    traceWire i (g::w) = traceWire i w := by simp [traceWire,h]

private theorem trace_cancel {g : Instr W} {u v : List (Instr W)}
    (h : SameTraces (g::u) (g::v)) : SameTraces u v := by
  intro i
  by_cases e : i ∈ footprint g
  · simpa only [trace_head g _ i e,List.cons.injEq,true_and] using h i
  · simpa only [trace_skip g _ i e] using h i

private theorem trace_nil {v : List (Instr W)} (h : SameTraces [] v) : v = [] := by
  cases v with
  | nil => rfl
  | cons g v =>
    have e := h g.1
    rw [trace_head g _ _ (target_mem g)] at e
    contradiction

private theorem trace_peel (g : Instr W) (v : List (Instr W))
    (h : ∀ i ∈ footprint g, ∃ s, traceWire i v = g::s) :
    ∃ l r, v = l ++ g::r ∧ ∀ a ∈ l, Disjoint (footprint g) (footprint a) := by
  induction v with
  | nil =>
    obtain ⟨s,hs⟩ := h _ (target_mem g)
    contradiction
  | cons a v ih =>
    by_cases e : a=g
    · exact ⟨[],v,by simp [e]⟩
    have hd : Disjoint (footprint g) (footprint a) := by
      apply Finset.disjoint_left.mpr
      intro i hi ha
      obtain ⟨s,hs⟩ := h i hi
      rw [trace_head a _ _ ha] at hs
      exact e (List.cons.inj hs).1
    obtain ⟨l,r,rfl,hl⟩ := ih (fun i hi => by
      have hn := Finset.disjoint_left.mp hd hi
      simpa only [trace_skip a v i hn] using h i hi)
    refine ⟨a::l,r,rfl,?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl|he
    · exact hd
    · exact hl _ he

private theorem trace_swap (g : Instr W) (l r : List (Instr W))
    (h : ∀ a ∈ l, Disjoint (footprint g) (footprint a)) :
    SameTraces (l ++ g::r) (g::(l++r)) := by
  intro i
  by_cases hi : i ∈ footprint g
  · have hz : traceWire i l = [] := List.filter_eq_nil_iff.mpr fun a ha => by
      simp [Finset.disjoint_left.mp (h _ ha) hi]
    simp only [traceWire,List.filter_append] at hz ⊢
    rw [hz]
    simp [hi,hz]
  · simp [traceWire,hi]

variable [Fintype W]

/-- The equal-trace criterion is sufficient both for permutation of the
occurrences and for exact unitary equality. -/
theorem SameTraces.correct {u v : List (Instr W)} (h : SameTraces u v) :
    u.Perm v ∧ value u = value v := by
  induction u generalizing v with
  | nil => rw [trace_nil h]; simp
  | cons g u ih =>
    obtain ⟨l,r,rfl,hl⟩ := trace_peel g v (fun i hi =>
      ⟨_,(h i).symm.trans (trace_head g u i hi)⟩)
    obtain ⟨p,e⟩ := ih (trace_cancel (g:=g) (v:=l++r)
      (fun i => (h i).trans (trace_swap g l r hl i)))
    have c : Commute (gate g) (value l) := by
      apply Commute.list_prod_right
      intro b hb
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
      exact disjoint_commute g a (hl a ha)
    refine ⟨(p.cons g).trans List.perm_middle.symm,?_⟩
    rw [product_cons,e,product_append,product_append,product_cons,← mul_assoc,c.eq,mul_assoc]

end QatlibQuantumCircuits.DepthOpt12.Hardware
