module

public import Mathlib.Algebra.Group.Hom.Basic

/-! # Removing the bath-only component of gate error

Khodjasteh et al., arXiv:1205.0217v3, §II, the `modB` expression
following Eq. (4). The normalized partial trace is a left inverse of the bath embedding.
-/

@[expose] public section

namespace QatlibQuantumCircuits.AutoCorrect12

/-- Subtract the embedded reduced error to retain the component surviving the
paper's bath-only quotient. -/
def removeBath {E B : Type*} [AddCommGroup E] [AddCommGroup B]
    (reduce : E →+ B) (embed : B →+ E) (err : E) : E :=
  err - embed (reduce err)

/-- The residual has zero reduced bath component if reduction is a left inverse
to the embedding. -/
theorem reduced_residual {E B : Type*} [AddCommGroup E] [AddCommGroup B]
    (reduce : E →+ B) (embed : B →+ E) (normalized : Function.LeftInverse reduce embed)
    (err : E) : reduce (removeBath reduce embed err) = 0 := by
  simp [removeBath, normalized (reduce err)]

/-- Removing the bath component a second time leaves the first residual intact. -/
theorem removeBath_idempotent {E B : Type*} [AddCommGroup E] [AddCommGroup B]
    (reduce : E →+ B) (embed : B →+ E) (normalized : Function.LeftInverse reduce embed)
    (err : E) : removeBath reduce embed (removeBath reduce embed err) = removeBath reduce embed err := by
  change removeBath reduce embed err - embed (reduce (removeBath reduce embed err)) = _
  simp [reduced_residual reduce embed normalized err]

end QatlibQuantumCircuits.AutoCorrect12
