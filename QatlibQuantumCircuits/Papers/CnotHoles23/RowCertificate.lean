module

public import QatlibQuantumCircuits.Papers.CnotHoles23.EveryTrace

/-!
# Exact row-by-row checking of finite parity examples

Computing by row addition avoids expanding products of dense matrices.
Each step is proved equal to left multiplication by the printed CNOT
parity. A pivot certificate checks both its row and its column.
-/

@[expose] public section

namespace QatlibQuantumCircuits.CnotHoles23.Check

open BinaryCircuit Matrix GraphCnot23

variable {Q : Type*} [DecidableEq Q]

def rows (M : Mat Q) : List (Cnot Q) → Mat Q
  | [] => M
  | g::gs => rows (M.updateRow g.target (M g.target + M g.control)) gs

variable [Fintype Q]

theorem rows_eq (M : Mat Q) (gs : List (Cnot Q)) : rows M gs = circuitParity gs * M := by
  induction gs generalizing M with
  | nil => simp [rows,circuitParity]
  | cons g gs ih =>
    rw [rows,ih,← Cnot.parity_mul]
    change _ = circuitParity ([g]++gs) * M
    rw [circuitParity_append,Matrix.mul_assoc]
    simp [circuitParity]

theorem certifies (gs : List (Cnot Q)) (M : Mat Q) (h : rows 1 gs = M) :
    circuitParity gs = M := by rw [rows_eq,mul_one] at h; exact h

structure Pivot (Q : Type*) where
  site : Q
  moves : List (Cnot Q)

def allMoves (ps : List (Pivot Q)) : List (Cnot Q) := ps.flatMap Pivot.moves

def test (M : Mat Q) (x : Q) :=
  decide (∀ i : Q, M x i = (1 : Mat Q) x i ∧ M i x = (1 : Mat Q) i x)

def check (P : Mat Q) : List (Pivot Q) → Bool
  | [] => decide (P = 1)
  | a::ps => test (rows P a.moves) a.site && check (rows P a.moves) ps

theorem test_fixed {M : Mat Q} {x : Q} (h : test M x) : Fixed M x := by
  rw [test,decide_eq_true_eq] at h
  exact ⟨funext fun i => (h i).1,fun i => (h i).2⟩

/-- A prefix check proves the exact pivot equations at each boundary. -/
theorem pivot {P : Mat Q} (l : List (Pivot Q)) (a : Pivot Q) (r : List (Pivot Q))
    (h : check P (l ++ a::r)) :
    Fixed (circuitParity (allMoves l ++ a.moves) * P) a.site := by
  induction l generalizing P with
  | nil =>
    have hf := test_fixed (Bool.and_eq_true _ _ |>.mp h).1
    rw [rows_eq] at hf
    exact hf
  | cons b l ih =>
    have hf := ih (Bool.and_eq_true _ _ |>.mp h).2
    rw [rows_eq,← Matrix.mul_assoc,← circuitParity_append] at hf
    rw [allMoves,List.flatMap_cons,List.append_assoc]
    exact hf

theorem reduced {P : Mat Q} {ps : List (Pivot Q)} (h : check P ps) :
    circuitParity (allMoves ps) * P = 1 := by
  induction ps generalizing P with
  | nil =>
    rw [check,decide_eq_true_eq] at h
    simp [h,allMoves,circuitParity]
  | cons a ps ih =>
    have hf := ih (Bool.and_eq_true _ _ |>.mp h).2
    rw [rows_eq,← Matrix.mul_assoc,← circuitParity_append] at hf
    exact hf

end QatlibQuantumCircuits.CnotHoles23.Check
