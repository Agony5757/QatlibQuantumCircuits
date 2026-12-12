module

import QatlibQuantumCircuits.Papers.FermionZx25.FermionParity
import QatlibQuantumCircuits.Papers.HoloZx26.OperatorPushing
import QatlibQuantumCircuits.Papers.MpoEquiv25.MpoTraceCheck
import QatlibQuantumCircuits.Papers.PartialEquiv22.PartialGram
import QatlibQuantumCircuits.Papers.QufiniteZx22.DimensionSplit
import QatlibQuantumCircuits.Papers.SemiringZx20.RowScaling
import QatlibQuantumCircuits.Papers.SimpleStabZx17.ZeroScalar
import QatlibQuantumCircuits.Papers.StabilizerZx14.GraphStabilizer

open QatlibQuantumCircuits Matrix

example {M N : Type*} (matrix : Matrix M N ℂ) :
    Zx.green 0 0 (Complex.exp ((Real.pi : ℂ) * Complex.I)) (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i) • matrix = 0 :=
  SimpleStabZx17.nullary_pi_absorbs matrix

example {V : Type*} [Fintype V] [DecidableEq V] (graph : SimpleGraph V)
    (u v : V) (state : (V → Bool) → ℂ) :
    StabilizerZx14.graphAction graph u (StabilizerZx14.graphAction graph v state) =
      StabilizerZx14.graphAction graph v (StabilizerZx14.graphAction graph u state) :=
  StabilizerZx14.graph_actions_commute graph u v state

example {I R : Type*} [Fintype I] [DecidableEq I] [Semiring R] (row : I) (a b : R) :
    SemiringZx20.rowScale row a * SemiringZx20.rowScale row b = SemiringZx20.rowScale row (a * b) :=
  SemiringZx20.row_scale_mul row a b

example (m n : ℕ) :
    QufiniteZx22.splitDim m n (R := ℂ) * (QufiniteZx22.splitDim m n (R := ℂ))ᵀ = 1 :=
  QufiniteZx22.split_bind m n

example (occupation : ℕ → ZMod 2) (index : ℕ) :
    FermionZx25.prefixParity occupation (index + 1) + FermionZx25.prefixParity occupation index =
      occupation index :=
  FermionZx25.parity_decodes occupation index

example {Logical Boundary : Type*} [Fintype Logical] [Fintype Boundary] [DecidableEq Logical]
    (encode : Matrix Boundary Logical ℂ) (boundary : Matrix Boundary Boundary ℂ)
    (isometry : encodeᴴ * encode = 1) (stabilizes : boundary * encode = encode) :
    encodeᴴ * boundary * encode = 1 :=
  HoloZx26.compress_stabilizer encode boundary isometry stabilizes

example {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (a : Matrix Y X ℂ) (b : Matrix Z X ℂ) :
    (∀ state, PartialEquiv22.outcomeProbability a state = PartialEquiv22.outcomeProbability b state) ↔
      aᴴ * a = bᴴ * b :=
  PartialEquiv22.equal_probability_iff_grams a b

example {Q : Type*} [Fintype Q] [DecidableEq Q] (op : Matrix Q Q ℂ) (unitary : opᴴ * op = 1) :
    ‖op.trace‖ = (Fintype.card Q : ℝ) ↔ ∃ phase : ℂ, ‖phase‖ = 1 ∧ op = phase • (1 : Matrix Q Q ℂ) :=
  MpoEquiv25.trace_norm_eq_dim_iff op unitary
