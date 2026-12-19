module

public import QatlibQuantumCircuits.Papers.CnotHoles23.ActiveBlock

/-!
# Crossing the last cut after isolating its endpoint

Once a logical row and column are unit vectors, the residual transformation
does not distinguish that coordinate from a saved identity coordinate.
This is what allows the next rectangular step to use the predecessor.
-/

@[expose] public section

namespace QatlibQuantumCircuits.CnotHoles23

open BinaryCircuit GraphCnot23 Matrix

variable {V H : Type*} [DecidableEq V] [DecidableEq H]

theorem live_fixed (e : Frame V H) {M : Mat V} {i : V} (h : Fixed M i) :
    Fixed (extendRows e M) (live e i) := by
  constructor
  · funext j
    obtain ⟨j,rfl⟩ := e.surjective j
    cases j <;> simp [extendRows,live,h.1,one_apply]
  · intro j
    obtain ⟨j,rfl⟩ := e.surjective j
    have hc := h.2
    unfold UnitColumn at hc
    cases j <;> simp [extendRows,live,hc,one_apply]

theorem swap_fixed {P : Mat V} {i j : V} (hi : Fixed P i) (hj : Fixed P j)
    (x y : V) : P (Equiv.swap i j x) (Equiv.swap i j y) = P x y := by
  let π := Equiv.swap i j
  have hf (k : V) (h : π k ≠ k) : Fixed P k := by
    by_cases e : k=i
    · exact e ▸ hi
    by_cases d : k=j
    · exact d ▸ hj
    exact (h (Equiv.swap_apply_of_ne_of_ne e d)).elim
  have hu : (1 : Mat V) (π x) (π y) = (1 : Mat V) x y := by simp [one_apply]
  change P (π x) (π y) = _
  by_cases hx : π x = x
  · by_cases hy : π y = y
    · rw [hx,hy]
    rw [(hf (π y) (π.injective.ne hy)).2,hu,← (hf y hy).2]
  · rw [(hf (π x) (π.injective.ne hx)).1,hu,← (hf x hx).1]

theorem cross_cut (e : Frame V H) (i : V) (h : H) {M : Mat V} (hm : Fixed M i) :
    extendRows (advance e i h) M = extendRows e M := by
  ext x y
  exact swap_fixed (live_fixed (1 : Frame V H) hm) (saved_fixed 1 M h) (e.symm x) (e.symm y)

variable [Fintype V] [Fintype H]

def parity (w : Word V H) : Mat (V ⊕ H) := circuitParity (temporal 1 w)

theorem unused_fixed (w : Word V H) (e : Frame V H) {h : H} (hh : h ∉ names w) :
    Fixed (circuitParity (temporal e w)) (saved e h) := by
  induction w generalizing e with
  | nil => exact ⟨rfl,fun _ => rfl⟩
  | cons a w ih =>
    cases a with
    | cx g =>
      change Fixed (circuitParity ([address e g] ++ temporal e w)) _
      rw [circuitParity_append,show circuitParity [address e g] =
        extendRows e g.parity by simp [circuitParity,address_parity]]
      exact (ih e hh).mul (saved_fixed _ _ _)
    | hole i k =>
      have he : h ≠ k ∧ h ∉ names w := by simpa [names,cuts] using hh
      have hr := ih (advance e i k) he.2
      rw [saved_advance,ite_eq_right he.1] at hr
      exact hr

/-- Each pending logical matrix acts only on the last endpoints. -/
def pending (w : Word V H) (M : Mat V) : Mat (V ⊕ H) :=
  extendRows (finish 1 w) M * parity w

theorem pending_fresh (w : Word V H) (M : Mat V) {h : H} (hh : h ∉ names w) :
    Fixed (pending w M) (.inr h) := by
  have he : saved (finish 1 w) h = Sum.inr h := fresh_port _ _ hh
  have hs := saved_fixed (finish 1 w) M h
  rw [he] at hs
  exact hs.mul (unused_fixed w 1 hh)

theorem pending_cx (w : Word V H) (g : Cnot V) (M : Mat V) :
    pending (w++[.cx g]) M = pending w (M * g.parity) := by
  simp only [pending,finish_append,finish,parity,temporal_append,temporal,
    circuitParity_append,extend_mul,Matrix.mul_assoc]
  simp [circuitParity,address_parity]

theorem pending_cut (w : Word V H) (M : Mat V) (i : V) (h : H) (gs : List (Cnot V))
    (hf : Fixed (circuitParity gs * M) i) :
    extendRows (advance (finish 1 w) i h) (circuitParity gs) * pending (w++[.hole i h]) M =
    pending w (circuitParity gs * M) := by
  simp only [pending,finish_append,finish,parity,temporal_append,temporal,List.append_nil,
    ← Matrix.mul_assoc,← extend_mul,cross_cut _ _ _ hf]

end QatlibQuantumCircuits.CnotHoles23
