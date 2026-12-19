module

public import QatlibQuantumCircuits.Papers.Hopps25.DoublePulse

/-!
# Endpoints in Eq. (22) and Algorithm 1
-/

@[expose] public section

namespace QatlibQuantumCircuits.Hopps25

open BinaryCircuit CnotHoles23

variable {V : Type*} [Fintype V]

theorem inclusive (ts : Assignment V) (b : Mask V) (M : Mat V) :
    count (ts ++ [(b,M)]) = count ts + population b := by simp [count]

/-- A free extra Boolean row can always be set false. -/
theorem padding_iff (ts : Assignment V) (M : Mat V) (k : ℕ) :
    (∃ b, count (ts ++ [(b,M)]) ≤ k) ↔ count ts ≤ k := by
  constructor
  · rintro ⟨b,hb⟩
    rw [inclusive] at hb
    exact (Nat.le_add_right ..).trans hb
  · exact fun h => ⟨fun _ => false,by simpa [inclusive,population] using h⟩

theorem extra (ts : Assignment Control.Q) (M : Mat Control.Q) :
    count (ts ++ [(Control.mask,M)]) = count ts + 1 := by
  rw [inclusive]
  exact congrArg (count ts + ·) (show population Control.mask = 1 by decide +kernel)

namespace Control

/-- The first horizon of the pulse instance has no serial solution. -/
theorem first_unsat : ¬ ∃ ts, Model pulse true ts ∧ ts.length = pulse.terms.length := by
  rw [serial_horizon]
  rintro ⟨gs,hg,h⟩
  have he := count_lower hg
  rw [h] at he
  exact (show ¬ (2 : ℕ) ≤ 1 by decide) he

theorem fresh_second : ∃ ts, Model pulse true ts ∧ ts.length = 2 :=
  (serial_horizon ..).mpr ⟨[a,a],compute_uncompute,rfl⟩

/-- A model retaining a full unsatisfiable first instance has no extension. -/
theorem stale_second :
    ¬ ∃ u v, (Model pulse true u ∧ u.length = pulse.terms.length) ∧
      Model pulse true v ∧ v.length = 2 :=
  fun ⟨u,_,h,_⟩ => first_unsat ⟨u,h⟩

end Control

end QatlibQuantumCircuits.Hopps25
