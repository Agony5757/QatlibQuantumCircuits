module

public import QatlibQuantumCircuits.Papers.Hopps25.Visits

/-!
# Placing all phases without changing the CNOT word
-/

@[expose] public section

namespace QatlibQuantumCircuits.Hopps25

open BinaryCircuit CnotHoles23 Matrix

variable {V H : Type*} [Fintype V] [DecidableEq V]

theorem place_one (w : Word V H) (A : Mat V) (h : H) (r : Bits V)
    (hv : Visits A (cnotList w) r) :
    ∃ u, cnotList u = cnotList w ∧ (records u A).Perm ((h,r) :: records w A) := by
  induction w generalizing A with
  | nil =>
    obtain ⟨i,rfl⟩ := (visits_nil A r).mp hv
    exact ⟨[.hole i h],rfl,List.Perm.refl _⟩
  | cons a w ih =>
    cases a with
    | cx g =>
      rcases (visits_cons A g (cnotList w) r).mp hv with ⟨i,rfl⟩|hv
      · exact ⟨.hole i h :: .cx g :: w,rfl,List.Perm.refl _⟩
      · obtain ⟨u,hu,hp⟩ := ih _ hv
        exact ⟨.cx g :: u,congrArg (g :: ·) hu,hp⟩
    | hole i k =>
      obtain ⟨u,hu,hp⟩ := ih A hv
      exact ⟨.hole i k :: u,hu,(hp.cons (k,A i)).trans (List.Perm.swap ..)⟩

/-- Completeness includes terms present before the first gate and after the last. -/
theorem place_iff (gs : List (Cnot V)) (A : Mat V) (rs : List (Record V H)) :
    (∃ u, cnotList u = gs ∧ (records u A).Perm rs) ↔
      ∀ p ∈ rs, Visits A gs p.2 := by
  constructor
  · rintro ⟨u,rfl,hu⟩ ⟨h,r⟩ hp
    exact recorded_visit (hu.mem_iff.mpr hp)
  · induction rs with
    | nil =>
      intro _
      refine ⟨gs.map Event.cx,?_,?_⟩
      · induction gs with
        | nil => rfl
        | cons g gs ih => exact congrArg (g :: ·) (ih (by simp))
      · suffices ∀ (l : List (Cnot V)) (M : Mat V), records (l.map Event.cx : Word V H) M = [] by
          rw [this]
        intro l
        induction l with
        | nil => intro M; rfl
        | cons g gs ih => intro M; exact ih (g.parity * M)
    | cons p rs ih =>
      intro hv
      obtain ⟨u,rfl,hu⟩ := ih (fun a ha => hv a (List.mem_cons_of_mem _ ha))
      obtain ⟨v,hg,hp⟩ := place_one u A p.1 p.2 (hv p List.mem_cons_self)
      exact ⟨v,hg,hp.trans (hu.cons p)⟩

/-- A specification separates graph, parity rows, initial matrix and goal. -/
structure Job (V H : Type*) where
  graph : SimpleGraph V
  start : Mat V
  goal : Mat V
  terms : List (Record V H)

def Job.Accepts (J : Job V H) (gs : List (Cnot V)) : Prop :=
  (∀ g ∈ gs, J.graph.Adj g.control g.target) ∧ circuitParity gs * J.start = J.goal ∧
    ∀ p ∈ J.terms, Visits J.start gs p.2

def Job.Realizes (J : Job V H) (u : Word V H) : Prop :=
  (∀ g ∈ cnotList u, J.graph.Adj g.control g.target) ∧
  circuitParity (cnotList u) * J.start = J.goal ∧ (records u J.start).Perm J.terms

theorem accepts_iff (J : Job V H) (gs : List (Cnot V)) :
    J.Accepts gs ↔ ∃ u, cnotList u = gs ∧ J.Realizes u := by
  unfold Job.Accepts Job.Realizes
  rw [← place_iff]
  constructor
  · rintro ⟨ha,hg,u,rfl,hp⟩
    exact ⟨u,rfl,ha,hg,hp⟩
  · rintro ⟨u,rfl,ha,hg,hp⟩
    exact ⟨ha,hg,u,rfl,hp⟩

end QatlibQuantumCircuits.Hopps25
