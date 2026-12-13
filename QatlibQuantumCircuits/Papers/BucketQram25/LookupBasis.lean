module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Finsupp.LSum

/-! # Reversible address-preserving lookup

arXiv:2506.16682v1, Eq. (1), binary data.
-/

@[expose] public section

namespace QatlibQuantumCircuits.BucketQram25

/-- Extend loading onto the zero data bit by a controlled XOR. -/
def query {A : Type*} (data : A → Bool) : (A × Bool) ≃ (A × Bool) where
  toFun ix := (ix.1, Bool.xor ix.2 (data ix.1))
  invFun ix := (ix.1, Bool.xor ix.2 (data ix.1))
  left_inv := by
    rintro ⟨i, bit⟩
    change (i, Bool.xor (Bool.xor bit (data i)) (data i)) = (i, bit)
    cases bit <;> cases data i <;> simp
  right_inv := by
    rintro ⟨i, bit⟩
    change (i, Bool.xor (Bool.xor bit (data i)) (data i)) = (i, bit)
    cases bit <;> cases data i <;> simp

/-- The coherent linear action induced by the basis permutation. -/
noncomputable def lookup {A : Type*} (data : A → Bool) :
    ((A × Bool) →₀ ℂ) ≃ₗ[ℂ] ((A × Bool) →₀ ℂ) :=
  Finsupp.domLCongr (query data)

/-- With input data bit zero the lookup writes the table value and
leaves both the address and its complex amplitude unchanged. -/
theorem lookup_basis {A : Type*} (data : A → Bool) (address : A) (amplitude : ℂ) :
    lookup data (Finsupp.single (address, false) amplitude) =
      Finsupp.single (address, data address) amplitude := by
  rw [lookup, Finsupp.domLCongr_single]
  change Finsupp.single (address, Bool.xor false (data address)) amplitude =
    Finsupp.single (address, data address) amplitude
  simp

/-- Applying the basis lookup twice uncomputes its temporary result. -/
theorem query_twice {A : Type*} (data : A → Bool) (input : A × Bool) :
    query data (query data input) = input :=
  (query data).left_inv input

end QatlibQuantumCircuits.BucketQram25
