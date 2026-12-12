module

public import Mathlib.Data.Fintype.Basic

/-! # Compute and restore for the clause registers

The SAT-oracle synthesis study arXiv:2101.05430v2, section Result and Method,
Algorithm 1. The clean-register branch loads the clause flags, queries
their conjunction, and uncomputes the loaded flags.
-/

@[expose] public section

namespace QatlibQuantumCircuits.SatOracle21

/-- Load each clause value by a reversible XOR into the corresponding scratch bit. -/
def loadFlags {n : ℕ} (flags scratch : Fin n → Bool) : Fin n → Bool :=
  fun i => Bool.xor (flags i) (scratch i)

/-- Applying the same loading operation twice restores any scratch register. -/
theorem loadFlags_twice {n : ℕ} (flags scratch : Fin n → Bool) :
    loadFlags flags (loadFlags flags scratch) = scratch := by
  funext i
  cases h₁ : flags i <;> cases h₂ : scratch i <;> simp [loadFlags, h₁, h₂]

/-- The clean-register query toggles the target exactly for a satisfied
conjunction, then applies the same load to restore the scratch bits. -/
def query {n : ℕ} (flags scratch : Fin n → Bool) (target : Bool) :
    (Fin n → Bool) × Bool :=
  let loaded := loadFlags flags scratch
  (loadFlags flags loaded, Bool.xor target (decide (∀ i, loaded i = true)))

/-- For a clean scratch register the resulting bit is the conjunction
query, with the scratch register restored. -/
theorem query_clean {n : ℕ} (flags : Fin n → Bool) (target : Bool) :
    query flags (fun _ => false) target =
      (fun _ => false, Bool.xor target (decide (∀ i, flags i = true))) := by
  have loaded : loadFlags flags (fun _ => false) = flags := by
    funext i
    cases h : flags i <;> simp [loadFlags, h]
  change (loadFlags flags (loadFlags flags (fun _ => false)),
    Bool.xor target (decide (∀ i, loadFlags flags (fun _ => false) i = true))) =
    (fun _ => false, Bool.xor target (decide (∀ i, flags i = true)))
  rw [loadFlags_twice, loaded]

end QatlibQuantumCircuits.SatOracle21
