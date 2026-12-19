module

public import QatlibQuantumCircuits.Papers.Hopps25.Mask

/-!
# Cardinalities in the two primary modes
-/

@[expose] public section

namespace QatlibQuantumCircuits.Hopps25

open BinaryCircuit

variable {V : Type*} {b : Mask V} {gs : List (Cnot V)}

theorem Clean.shared {g f : Cnot V} (h : Clean gs) (hg : g ∈ gs) (hf : f ∈ gs)
    {i : V} (hi : Hits i (ends g)) (hj : Hits i (ends f)) : g = f := by
  induction gs with
  | nil => contradiction
  | cons a gs ih =>
    obtain ⟨ha,hc⟩ := List.pairwise_cons.mp h
    rw [List.mem_cons] at hg hf
    rcases hg with rfl|hga <;> rcases hf with rfl|hfa
    · rfl
    · exact False.elim (ha f hfa i hi hj)
    · exact False.elim (ha g hga i hj hi)
    · exact ih hc hga hfa

theorem clean_of_distinct (hn : (gs.map ends).Nodup)
    (hu : ∀ g ∈ gs, ∀ f ∈ gs, ∀ i, Hits i (ends g) → Hits i (ends f) → ends g = ends f) :
    Clean gs := by
  induction gs with
  | nil => exact .nil
  | cons g gs ih =>
    obtain ⟨h,hn⟩ := List.nodup_cons.mp hn
    apply List.pairwise_cons.mpr
    refine ⟨fun f hf i hg hi => h ?_,ih hn (fun a ha f hf =>
      hu a (List.mem_cons_of_mem _ ha) f (List.mem_cons_of_mem _ hf))⟩
    rw [hu g List.mem_cons_self f (List.mem_cons_of_mem _ hf) i hg hi]
    exact List.mem_map_of_mem hf

theorem Represents.parallel (hb : Represents b gs) : Matching b ↔ Clean gs := by
  constructor
  · intro h
    exact clean_of_distinct hb.1 (fun _ hg _ hf => h _ _ (hb.on hg) (hb.on hf))
  · intro h e f he hf i hi hj
    obtain ⟨a,ha,rfl⟩ := hb.gate he
    obtain ⟨c,hc,rfl⟩ := hb.gate hf
    exact congrArg ends (h.shared ha hc hi hj)

def Cards (serial : Bool) (b : Mask V) : Prop :=
  AtLeast b ∧ (if serial then AtMost b else Matching b)

def LayerOK (serial : Bool) (gs : List (Cnot V)) : Prop :=
  gs ≠ [] ∧ Clean gs ∧ (serial = true → gs.length = 1)

theorem Represents.cards (hb : Represents b gs) (serial : Bool) :
    Cards serial b ↔ LayerOK serial gs := by
  cases serial with
  | false => simp [Cards,LayerOK,hb.nonempty,hb.parallel]
  | true =>
    simp only [Cards,ite_true,hb.serial,LayerOK,true_implies]
    constructor
    · intro h
      obtain ⟨g,rfl⟩ := List.length_eq_one_iff.mp h
      exact ⟨by simp, by simp [Clean],rfl⟩
    · exact fun h => h.2.2

end QatlibQuantumCircuits.Hopps25
