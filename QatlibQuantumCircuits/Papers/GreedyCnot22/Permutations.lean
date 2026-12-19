module

public import Mathlib.Data.Matrix.PEquiv
public import QatlibQuantumCircuits.Concepts.BinaryCircuit.Cnot

/-!
# Row and column permutations in a synthesis

Goubault de Brugière et al., arXiv:2201.06508v1, §§2.2 and 4.2.
Our convention is that row i of the permutation matrix is the unit row
at σ(i). Hence left multiplication reads rows along σ and right
multiplication reads columns along its inverse.
-/

@[expose] public section

namespace QatlibQuantumCircuits.GreedyCnot22

open BinaryCircuit

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) (ZMod 2)
local notation "Perm" => Equiv.Perm (Fin n)

/-- The binary permutation matrix in the row convention of Mathlib. -/
abbrev perm (σ : Perm) : Mat := σ.toPEquiv.toMatrix

/-- The permutation associated to a pure relabelling of the identity. -/
theorem perm_apply (σ : Perm) (i j : Fin n) :
    perm σ i j = if σ i = j then 1 else 0 := by
  rw [perm, PEquiv.toMatrix_toPEquiv_eq, Matrix.submatrix_apply, Matrix.one_apply]
  rfl

/-- Left multiplication reorders the rows. -/
theorem perm_mul (σ : Perm) (A : Mat) (i j : Fin n) :
    (perm σ * A) i j = A (σ i) j := by
  rw [perm, PEquiv.toMatrix_toPEquiv_mul]
  rfl

/-- Right multiplication reorders the columns by the inverse permutation. -/
theorem mul_perm (A : Mat) (σ : Perm) (i j : Fin n) :
    (A * perm σ) i j = A i (σ.symm j) := by
  rw [perm, PEquiv.mul_toMatrix_toPEquiv]
  rfl

/-- Matrix multiplication composes row relabellings in reading order. -/
theorem perm_comp (σ τ : Perm) : perm σ * perm τ = perm (σ.trans τ) := by
  ext i j
  rw [perm_mul, perm_apply, perm_apply]
  rfl

/-- The inverse relabelling cancels on the right. -/
theorem perm_cancel (σ : Perm) : perm σ * perm σ.symm = 1 := by
  ext i j
  simp [perm_mul, Matrix.one_apply]

/-- The identity relabelling is free. -/
theorem perm_refl : perm (Equiv.refl (Fin n)) = 1 := by
  ext i j
  simp [Matrix.one_apply]

/-- An output relabelling is reversible. -/
theorem perm_unit (σ : Perm) : IsUnit (perm σ) :=
  ⟨⟨_, perm σ.symm, perm_cancel σ, perm_cancel σ.symm⟩, rfl⟩

/-- Conjugation relabels every wire of an ordered CNOT word with
the inverse row permutation, preserving its length. -/
theorem relabel_word (σ : Perm) (gs : List (Cnot (Fin n))) :
    ∃ ws : List (Cnot (Fin n)), ws.length = gs.length ∧
      circuitParity ws = perm σ * circuitParity gs * perm σ.symm := by
  let relabel (g : Cnot (Fin n)) : Cnot (Fin n) :=
    ⟨σ.symm g.control, σ.symm g.target, σ.symm.injective.ne g.distinct⟩
  have single (g : Cnot (Fin n)) :
      (relabel g).parity = perm σ * g.parity * perm σ.symm := by
    ext i j
    rw [mul_perm, perm_mul]
    simp [Cnot.parity, Matrix.transvection, relabel, Matrix.single_apply,
      Matrix.one_apply, Equiv.symm_apply_eq]
  refine ⟨gs.map relabel, List.length_map relabel, ?_⟩
  induction gs with
  | nil => simp [circuitParity, perm_cancel]
  | cons g gs ih =>
    rw [List.map_cons, show circuitParity (relabel g :: gs.map relabel) =
        circuitParity (gs.map relabel) * (relabel g).parity by simp [circuitParity],
      ih, single, show circuitParity (g :: gs) = circuitParity gs * g.parity by simp [circuitParity]]
    have cancel : perm σ.symm * perm σ = 1 := perm_cancel σ.symm
    simp only [mul_assoc]
    rw [← mul_assoc (perm σ.symm) (perm σ), cancel, one_mul]

/-- Move both permutations to the output of the implementation of P₁ A P₂.
The result counts both factor words exactly. The final wire permutation is
specified as a matrix and is not charged to the CNOT word. -/
theorem defer_permutations (σ τ : Perm) (A : Mat) (ls us : List (Cnot (Fin n)))
    (factor : perm σ * A * perm τ = circuitParity ls * circuitParity us) :
    ∃ ws : List (Cnot (Fin n)), ws.length = us.length + ls.length ∧
      A = perm (σ.symm.trans τ.symm) * circuitParity ws := by
  obtain ⟨ws, size, rel⟩ := relabel_word τ (us ++ ls)
  refine ⟨ws, size.trans List.length_append, ?_⟩
  rw [rel, circuitParity_append, ← factor, ← perm_comp]
  have left : perm σ.symm * perm σ = 1 := perm_cancel σ.symm
  have right : perm τ.symm * perm τ = 1 := perm_cancel τ.symm
  simp only [mul_assoc, perm_cancel, mul_one]
  rw [← mul_assoc (perm τ.symm) (perm τ), right, one_mul,
    ← mul_assoc, left, one_mul]

end QatlibQuantumCircuits.GreedyCnot22
