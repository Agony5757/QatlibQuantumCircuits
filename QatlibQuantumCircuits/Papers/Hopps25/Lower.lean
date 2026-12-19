module

public import QatlibQuantumCircuits.Papers.Hopps25.Capacity

/-!
# Safe starting bounds from newly exposed rows
-/

@[expose] public section

namespace QatlibQuantumCircuits.Hopps25

open BinaryCircuit CnotHoles23 Matrix

variable {V H : Type*} [Fintype V] [DecidableEq V]

def created : Mat V → List (Cnot V) → List (Bits V)
  | _, [] => []
  | A, g::gs => (g.parity * A) g.target :: created (g.parity * A) gs

theorem created_length (A : Mat V) (gs : List (Cnot V)) :
    (created A gs).length = gs.length := by
  induction gs generalizing A with
  | nil => rfl
  | cons g gs ih => simp [created,ih]

theorem first_seen {gs : List (Cnot V)} {r : Bits V} {A : Mat V} :
    Visits A gs r ↔ (∃ i, A i = r) ∨ r ∈ created A gs := by
  induction gs generalizing A with
  | nil => simp [created]
  | cons g gs ih =>
    rw [visits_cons,ih,created,List.mem_cons]
    constructor
    · rintro (he|⟨i,he⟩|he)
      · exact Or.inl he
      · by_cases hi : i = g.target
        · subst i; exact Or.inr (Or.inl he.symm)
        · rw [Cnot.parity_mul,updateRow_ne hi] at he
          exact Or.inl ⟨i,he⟩
      · exact Or.inr (Or.inr he)
    · rintro (he|rfl|he)
      · exact Or.inl he
      · exact Or.inr (Or.inl ⟨g.target,rfl⟩)
      · exact Or.inr (Or.inr he)

def newRows (J : Job V H) : Finset (Bits V) :=
  (J.terms.map Prod.snd).toFinset \ (Finset.univ.image fun i => J.start i)

theorem count_bound {J : Job V H} {gs : List (Cnot V)} (h : J.Accepts gs) :
    (newRows J).card ≤ gs.length := by
  have hs : newRows J ⊆ (created J.start gs).toFinset := by
    intro r hr
    obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp hr
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    apply List.mem_toFinset.mpr
    apply (first_seen.mp (h.2.2 p hp)).resolve_left
    rintro ⟨i,hi⟩
    exact hn (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩)
  exact (Finset.card_le_card hs).trans ((List.toFinset_card_le _).trans_eq (created_length ..))

theorem depth_bound {J : Job V H} {ls : Layers V} {s : Bool} (h : Solution J s ls) :
    (newRows J).card ≤ ls.length * (Fintype.card V / 2) :=
  (count_bound h.2).trans h.1.capacity

end QatlibQuantumCircuits.Hopps25
