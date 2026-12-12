module

import QatlibQuantumCircuits.Papers.BlockZxz15.XGroup
import QatlibQuantumCircuits.Papers.CartanQsd08.SquareFactor
import QatlibQuantumCircuits.Papers.DavioLayout25.Expansion
import QatlibQuantumCircuits.Papers.DiagPrecision24.RowBound
import QatlibQuantumCircuits.Papers.MultiQudit15.ControlledZ
import QatlibQuantumCircuits.Papers.OneQuery23.DiagonalPhase
import QatlibQuantumCircuits.Papers.QutritNormal18.WeylPair
import QatlibQuantumCircuits.Papers.TensorEncode20.Compression

open QatlibQuantumCircuits Qatlib.Concepts.Execution.WorkspaceCP
open scoped BigOperators Kronecker Matrix

example {G : Type*} [Group G] (θ : G →* G) (M : G) (hM : θ M = M⁻¹) :
    θ M⁻¹ * M = M ^ 2 := by
  simpa using CartanQsd08.factor_square θ (map_one θ) hM

example (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    BlockZxz15.blockX A * BlockZxz15.blockX B = BlockZxz15.blockX (A * B) :=
  BlockZxz15.blockX_mul A B

example :
    (MultiQudit15.controlledZ (2 : Fin 3) (1 : Fin 4)).submatrix
      (Equiv.prodComm (Fin 4) (Fin 3)) (Equiv.prodComm (Fin 4) (Fin 3)) =
        MultiQudit15.controlledZ (1 : Fin 4) (2 : Fin 3) :=
  MultiQudit15.controlledZ_swap 2 1

example (ω : ℂ) (h : ω ^ 3 = 1) :
    QutritNormal18.clock ω * QutritNormal18.shift =
      ω • (QutritNormal18.shift * QutritNormal18.clock ω) :=
  QutritNormal18.clock_shift ω h

example (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : U * Uᴴ = 1) {ε : ℝ}
    (small : (∑ j ∈ Finset.univ.erase 1, Complex.normSq (U 1 j)) ≤ ε ^ 2) :
    1 - ε ^ 2 ≤ Complex.normSq (U 1 1) :=
  DiagPrecision24.diag_ge U hU 1 small

example (U : Matrix (Fin 4) (Fin 4) ℂ) (V : Matrix (Fin 2) (Fin 2) ℂ)
    (L R : Matrix (Fin 4) (Fin 2) ℂ) (L' R' : Matrix (Fin 2) (Fin 1) ℂ) :
    compress (L ⊗ₖ L') (U ⊗ₖ V) (R ⊗ₖ R') = compress L U R ⊗ₖ compress L' V R' :=
  TensorEncode20.compress_tensor U V L R L' R'

example (p q : ZMod 2) : DavioLayout25.toggle 1 (p + q) p = q := by
  simpa using DavioLayout25.davio_cofactor 1 p q

example (a : Fin 4 → ℂ)
    (maps : Matrix.diagonal a *ᵥ (fun _ => (2 : ℂ)⁻¹) = Pi.single 2 1) :
    a 2 = 2 := by
  simpa using OneQuery23.forced_diagonal a 2 (inv_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0)) maps
