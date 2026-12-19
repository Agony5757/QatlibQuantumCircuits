module

public import QatlibQuantumCircuits.Papers.Hopps25.Index

/-!
# Edge presence and occurrence-level noninterference
-/

@[expose] public section

namespace QatlibQuantumCircuits.Hopps25.Level

open BinaryCircuit

variable {V : Type*} {K : ℕ}

/-- Eq. (17) as a relation. In a serial model, exactly one edge is true in each cell. -/
def Presence (f : Fin K → Fin K) (g : Fin K → Cnot V) (L : Fin K → Mask V) :=
  ∀ l e, L l e = true ↔ ∃ k, f k = l ∧ ends (g k) = e

def flags [DecidableEq V] (f : Fin K → Fin K) (g : Fin K → Cnot V) : Fin K → Mask V :=
  fun l e => decide (∃ k, f k = l ∧ ends (g k) = e)

theorem present [DecidableEq V] (f : Fin K → Fin K) (g : Fin K → Cnot V) :
    Presence f g (flags f g) := by simp [Presence,flags]

def Separate (f : Fin K → Fin K) (g : Fin K → Cnot V) :=
  ∀ i j, i ≠ j → f i = f j → Apart (g i) (g j)

def OncePerEdge (f : Fin K → Fin K) (g : Fin K → Cnot V) :=
  ∀ i j, f i = f j → ends (g i) = ends (g j) → i = j

theorem Presence.match_iff {f : Fin K → Fin K} {g : Fin K → Cnot V} {L : Fin K → Mask V}
    (hp : Presence f g L) :
    (∀ l, Matching (L l)) ↔
    ∀ i j, f i = f j → ends (g i) = ends (g j) ∨ Apart (g i) (g j) := by
  constructor
  · intro h i j he
    by_cases ha : ends (g i) = ends (g j)
    · exact Or.inl ha
    exact Or.inr (fun q hi hj => ha (h (f j) _ _
      ((hp _ _).mpr ⟨i,he,rfl⟩) ((hp _ _).mpr ⟨j,rfl,rfl⟩) q hi hj))
  · intro h l e a he ha q hi hj
    obtain ⟨i,hf,rfl⟩ := (hp _ _).mp he
    obtain ⟨j,hg,rfl⟩ := (hp _ _).mp ha
    exact (h i j (hf.trans hg.symm)).resolve_right (fun hn => hn q hi hj)

theorem Presence.corrected {f : Fin K → Fin K} {g : Fin K → Cnot V} {L : Fin K → Mask V}
    (hp : Presence f g L) :
    (∀ l, Matching (L l)) ∧ OncePerEdge f g ↔ Separate f g := by
  rw [hp.match_iff]
  constructor
  · rintro ⟨h,hu⟩ i j hn he
    exact (h i j he).resolve_left (fun h' => hn (hu i j he h'))
  · intro h
    constructor
    · intro i j he
      by_cases hn : i = j
      · rw [hn]; exact Or.inl rfl
      · exact Or.inr (h i j hn he)
    · intro i j he ha
      by_contra hn
      exact h i j hn he (g i).control (Or.inl rfl) (by rw [← ha]; exact Or.inl rfl)

end QatlibQuantumCircuits.Hopps25.Level
