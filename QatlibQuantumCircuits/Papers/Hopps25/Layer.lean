module

public import QatlibQuantumCircuits.Papers.Hopps25.Visits

/-!
# Noninterfering CNOT layers and boundary parities
-/

@[expose] public section

namespace QatlibQuantumCircuits.Hopps25

open BinaryCircuit CnotHoles23 Matrix

variable {V : Type*}

def ends (g : Cnot V) : V × V := (g.control,g.target)

theorem ends_injective : Function.Injective (ends : Cnot V → V × V) := by
  rintro ⟨a,b,h⟩ ⟨c,d,k⟩ e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  rfl

def Hits (i : V) (e : V × V) := i = e.1 ∨ i = e.2

def Apart (g f : Cnot V) := ∀ i, Hits i (ends g) → ¬ Hits i (ends f)

theorem Apart.symm {g f : Cnot V} (h : Apart g f) : Apart f g :=
  fun i hi hg => h i hg hi

def Clean (gs : List (Cnot V)) := gs.Pairwise Apart

theorem Clean.nodup {gs : List (Cnot V)} (h : Clean gs) : (gs.map ends).Nodup := by
  rw [List.Nodup,List.pairwise_map]
  exact List.Pairwise.imp (fun {a b} e hab =>
    e a.target (Or.inr rfl) (by rw [← hab]; exact Or.inr rfl)) h

variable [Fintype V] [DecidableEq V]

theorem cons_mul (g : Cnot V) (gs : List (Cnot V)) (A : Mat V) :
    circuitParity (g::gs) * A = circuitParity gs * (g.parity * A) := by
  change circuitParity ([g] ++ gs) * _ = _
  rw [circuitParity_append,mul_assoc,show circuitParity [g] = g.parity by simp [circuitParity]]

theorem fixed_row {gs : List (Cnot V)} (A : Mat V) {i : V}
    (h : ∀ g ∈ gs, i ≠ g.target) : (circuitParity gs * A) i = A i := by
  induction gs generalizing A with
  | nil => simp [circuitParity]
  | cons g gs ih =>
    rw [cons_mul,ih _ (fun f hf => h f (List.mem_cons_of_mem g hf)),Cnot.parity_mul]
    exact updateRow_ne (h g List.mem_cons_self)

theorem Clean.target {gs : List (Cnot V)} (hc : Clean gs) (A : Mat V)
    {g : Cnot V} (hg : g ∈ gs) :
    (circuitParity gs * A) g.target = A g.target + A g.control := by
  induction gs generalizing A with
  | nil => contradiction
  | cons f gs ih =>
    obtain ⟨ha,hc⟩ := List.pairwise_cons.mp hc
    rw [cons_mul]
    rcases List.mem_cons.mp hg with rfl|hg
    · rw [fixed_row _ (fun a hh he => ha a hh g.target (Or.inr rfl) (Or.inr he))]
      rw [Cnot.parity_mul,updateRow_self]
    · have ht : g.target ≠ f.target := fun he => ha g hg g.target (Or.inr he) (Or.inr rfl)
      have hx : g.control ≠ f.target := fun he => ha g hg g.control (Or.inr he) (Or.inl rfl)
      rw [ih hc _ hg,Cnot.parity_mul]
      simp [ht,hx]

/-- During one matching, each row is either its initial or its final value. -/
theorem Clean.visits {gs : List (Cnot V)} (hc : Clean gs) (A : Mat V) (r : Bits V) :
    Visits A gs r ↔ (∃ i, A i = r) ∨ ∃ i, (circuitParity gs * A) i = r := by
  constructor
  · rintro ⟨l,t,i,rfl,rfl⟩
    by_cases h : ∀ g ∈ l, i ≠ g.target
    · exact Or.inl ⟨i,(fixed_row A h).symm⟩
    · push Not at h
      obtain ⟨g,hg,rfl⟩ := h
      have hl : Clean l := (List.pairwise_append.mp hc).1
      exact Or.inr ⟨g.target,(hc.target A (List.mem_append_left _ hg)).trans (hl.target A hg).symm⟩
  · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact visits_first _ _ _
    · exact visits_last _ _ _

end QatlibQuantumCircuits.Hopps25
