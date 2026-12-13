module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Logic.Equiv.Defs

/-! # Logical routing on the two encoded address branches

arXiv:2505.13958v1, Eq. (1) and Fig. 1.
-/

@[expose] public section

namespace QatlibQuantumCircuits.CoherRouter25

/-- The logical branch permutation of the input, left, and right registers.
The intermediate address is extended by the identity. -/
def route {A : Type*} (address : Fin 3) (v : A × A × A) : A × A × A :=
  if address = 0 then (v.2.1, v.1, v.2.2)
  else if address = 2 then (v.2.2, v.2.1, v.1)
  else v

/-- The encoded left and right controls select their matching SWAP. -/
theorem selected_routes {A : Type*} (x l r : A) :
    route 0 (x, l, r) = (l, x, r) ∧ route 2 (x, l, r) = (r, l, x) := by
  constructor <;> rfl

/-- Running the same address-controlled router twice recovers the data. -/
theorem route_involutive {A : Type*} (address : Fin 3) (v : A × A × A) :
    route address (route address v) = v := by
  rcases v with ⟨x, l, r⟩
  unfold route
  by_cases h₀ : address = 0
  · simp [h₀]
  by_cases h₂ : address = 2
  · simp [h₂]
  · simp [h₀, h₂]

end QatlibQuantumCircuits.CoherRouter25
