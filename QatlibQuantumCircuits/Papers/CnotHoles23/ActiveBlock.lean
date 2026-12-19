module

public import QatlibQuantumCircuits.Papers.CnotHoles23.TemporalParity
public import QatlibQuantumCircuits.Papers.GraphCnot23.Elimination
public import Mathlib.Data.Matrix.Block

/-!
# Row operations on the active rectangle of Algorithm 4

Block extension acts as a logical row operation on the current endpoints
and as identity on all saved outputs. The rectangle keeps every input
column. Its entries determine the entire update without rewriting the
other rows.
-/

@[expose] public section

namespace QatlibQuantumCircuits.CnotHoles23

open Matrix BinaryCircuit GraphCnot23
open scoped Matrix

abbrev Mat (V : Type*) := Matrix V V F

variable {V H : Type*}

def activeRows (e : Frame V H) (P : Mat (V ⊕ H)) : Matrix V (V ⊕ H) F :=
  Matrix.of fun i => P (live e i)

variable [DecidableEq H]

/-- Act on the currently live rows of the temporal register. -/
def extendRows (e : Frame V H) (M : Mat V) : Mat (V ⊕ H) :=
  (fromBlocks M 0 0 (1 : Mat H)).submatrix e.symm e.symm

@[simp] theorem live_entry (e : Frame V H) (M : Mat V) (i j : V) :
    extendRows e M (live e i) (live e j) = M i j := by simp [extendRows,live]

@[simp] theorem saved_entry (e : Frame V H) (M : Mat V) (h k : H) :
    extendRows e M (saved e h) (saved e k) = (1 : Mat H) h k := by simp [extendRows,saved]

@[simp] theorem live_saved (e : Frame V H) (M : Mat V) (i : V) (h : H) :
    extendRows e M (live e i) (saved e h) = 0 := by simp [extendRows,live,saved]

@[simp] theorem saved_live (e : Frame V H) (M : Mat V) (h : H) (i : V) :
    extendRows e M (saved e h) (live e i) = 0 := by simp [extendRows,live,saved]

variable [DecidableEq V]

theorem extend_one (e : Frame V H) : extendRows e 1 = 1 := by
  have h : fromBlocks (1 : Mat V) 0 0 (1 : Mat H) = (1 : Mat (V ⊕ H)) := by
    ext i j;cases i <;> cases j <;> simp [one_apply]
  rw [extendRows,h,submatrix_one_equiv]

/-- Exactly the row and column isolation condition, without deleting a label. -/
def Fixed (P : Mat V) (i : V) : Prop := P i = (1 : Mat V) i ∧ UnitColumn P i

theorem saved_fixed (e : Frame V H) (M : Mat V) (h : H) :
    Fixed (extendRows e M) (saved e h) := by
  constructor
  · funext j
    obtain ⟨j,rfl⟩ := e.surjective j
    cases j <;> simp [extendRows,saved,one_apply]
  · intro j
    obtain ⟨j,rfl⟩ := e.surjective j
    cases j <;> simp [extendRows,saved,one_apply]

variable [Fintype V] [Fintype H]

theorem Fixed.mul {P Q : Mat V} {i : V} (hp : Fixed P i) (hq : Fixed Q i) :
    Fixed (P*Q) i := by
  refine ⟨?_,fun j => (hq.2.mul_right P j).trans (hp.2 j)⟩
  funext j
  exact (show (P*Q) i j = (1*Q) i j by simp only [mul_apply,hp.1]).trans
    (by rw [one_mul,hq.1])

omit [DecidableEq V] in
theorem extend_mul (e : Frame V H) (M N : Mat V) :
    extendRows e (M*N) = extendRows e M * extendRows e N := by
  rw [extendRows,extendRows,extendRows,submatrix_mul_equiv,fromBlocks_multiply]
  simp

omit [DecidableEq V] in
theorem active_update (e : Frame V H) (M : Mat V) (P : Mat (V ⊕ H)) :
    activeRows e (extendRows e M * P) = M * activeRows e P := by
  ext i j
  rw [activeRows,of_apply,mul_apply,← Equiv.sum_comp e,Fintype.sum_sum_type]
  simp [activeRows,mul_apply,extendRows,live]

theorem inactive_update (e : Frame V H) (M : Mat V) (P : Mat (V ⊕ H)) (h : H) :
    (extendRows e M * P) (saved e h) = P (saved e h) := by
  funext j
  have he := (saved_fixed e M h).1
  exact (show (extendRows e M * P) (saved e h) j = (1 * P) (saved e h) j by
    simp only [mul_apply,he]).trans (by rw [one_mul])

omit [Fintype V] [Fintype H] in
theorem address_parity (e : Frame V H) (g : Cnot V) :
    (address e g).parity = extendRows e g.parity := by
  ext x y
  obtain ⟨x,rfl⟩ := e.surjective x
  obtain ⟨y,rfl⟩ := e.surjective y
  cases x <;> cases y <;>
    simp [Cnot.parity,Matrix.transvection,extendRows,address,live,one_apply,Matrix.single_apply]

theorem address_word (e : Frame V H) (gs : List (Cnot V)) :
    circuitParity (gs.map (address e)) = extendRows e (circuitParity gs) := by
  induction gs with
  | nil => simp [circuitParity,extend_one]
  | cons g gs ih =>
    change circuitParity ([address e g] ++ gs.map (address e)) = extendRows e (circuitParity ([g]++gs))
    rw [circuitParity_append,circuitParity_append,ih,extend_mul]
    simp [circuitParity,address_parity]

end QatlibQuantumCircuits.CnotHoles23
