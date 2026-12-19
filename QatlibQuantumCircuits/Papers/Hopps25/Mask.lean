module

public import QatlibQuantumCircuits.Papers.Hopps25.Layer

/-!
# Boolean edge variables and the pointwise cardinalities

A full mask stores false off the coupling map. Its restriction to
directed physical edges contains exactly the independent variables.
-/

@[expose] public section

namespace QatlibQuantumCircuits.Hopps25

open BinaryCircuit

abbrev Mask (V : Type*) := V × V → Bool

variable {V : Type*}

def Supported (G : SimpleGraph V) (b : Mask V) : Prop :=
  ∀ e, b e = true → G.Adj e.1 e.2

def AtLeast (b : Mask V) : Prop := ∃ e, b e = true

def AtMost (b : Mask V) : Prop := ∀ e f, b e = true → b f = true → e = f

def Matching (b : Mask V) : Prop :=
  ∀ e f, b e = true → b f = true → ∀ i, Hits i e → Hits i f → e = f

def Represents (b : Mask V) (gs : List (Cnot V)) : Prop :=
  (gs.map ends).Nodup ∧ ∀ e, b e = true ↔ e ∈ gs.map ends

theorem gates_of_edges {G : SimpleGraph V} {es : List (V × V)}
    (h : ∀ e ∈ es, G.Adj e.1 e.2) : ∃ gs : List (Cnot V), gs.map ends = es := by
  induction es with
  | nil => exact ⟨[],rfl⟩
  | cons e es ih =>
    obtain ⟨gs,rfl⟩ := ih (fun f hf => h f (List.mem_cons_of_mem _ hf))
    exact ⟨⟨e.1,e.2,(h e List.mem_cons_self).ne⟩ :: gs,rfl⟩

theorem Supported.list [Fintype V] {G : SimpleGraph V} {b : Mask V} (h : Supported G b) :
    ∃ gs, Represents b gs := by
  let s := Finset.univ.filter (fun e => b e = true)
  have hs (e) : e ∈ s.toList ↔ b e = true := by simp [s]
  obtain ⟨gs,he⟩ := gates_of_edges (G := G) (es := s.toList) (fun e hm => h e ((hs e).mp hm))
  exact ⟨gs,by unfold Represents; rw [he]; exact ⟨s.nodup_toList,fun e => (hs e).symm⟩⟩

def encodeLayer [DecidableEq V] (gs : List (Cnot V)) : Mask V :=
  fun e => decide (e ∈ gs.map ends)

theorem Clean.represents [DecidableEq V] {gs : List (Cnot V)} (hc : Clean gs) :
    Represents (encodeLayer gs) gs := ⟨hc.nodup,by simp [encodeLayer]⟩

variable {b : Mask V} {gs : List (Cnot V)}

theorem Represents.on (hb : Represents b gs) {g : Cnot V} (hg : g ∈ gs) :
    b (ends g) = true := (hb.2 _).mpr (List.mem_map_of_mem hg)

theorem Represents.gate (hb : Represents b gs) {e : V × V} (he : b e = true) :
    ∃ g ∈ gs, ends g = e := List.mem_map.mp ((hb.2 _).mp he)

theorem Represents.domain (hb : Represents b gs) (G : SimpleGraph V) :
    Supported G b ↔ ∀ g ∈ gs, G.Adj g.control g.target := by
  constructor
  · exact fun h g hg => h _ (hb.on hg)
  · intro h e he
    obtain ⟨g,hg,rfl⟩ := hb.gate he
    exact h g hg

theorem Represents.nonempty (hb : Represents b gs) : AtLeast b ↔ gs ≠ [] := by
  constructor
  · rintro ⟨e,he⟩ rfl
    obtain ⟨g,hg,_⟩ := hb.gate he
    contradiction
  · intro h
    obtain ⟨g,hg⟩ := List.exists_mem_of_ne_nil _ h
    exact ⟨_,hb.on hg⟩

theorem Represents.serial (hb : Represents b gs) : AtLeast b ∧ AtMost b ↔ gs.length = 1 := by
  constructor
  · rintro ⟨ha,hu⟩
    have hne := hb.nonempty.mp ha
    match gs with
    | [] => contradiction
    | [g] => rfl
    | g :: f :: us =>
      have hn := (List.nodup_cons.mp hb.1).1
      have he := hu _ _ (hb.on (g := g) List.mem_cons_self)
        (hb.on (g := f) (List.mem_cons_of_mem _ List.mem_cons_self))
      exact False.elim (hn (by rw [he]; exact List.mem_cons_self))
  · intro hl
    obtain ⟨g,rfl⟩ := List.length_eq_one_iff.mp hl
    refine ⟨⟨_,hb.on List.mem_cons_self⟩,fun e f he hf => ?_⟩
    simpa [hb.2] using ((show e = ends g by simpa using (hb.2 _).mp he).trans
      (show f = ends g by simpa using (hb.2 _).mp hf).symm)

end QatlibQuantumCircuits.Hopps25
