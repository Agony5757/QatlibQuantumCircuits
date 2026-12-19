module

public import QatlibQuantumCircuits.Papers.CnotHoles23.CombSynth

/-!
# A two-sided criterion for extractibility

For a potential pivot x, unavailable rows y cannot remove an entry P[y,x].
Dually, clearing the pivot row requires the x-th inverse row to have no
coefficient at any such y. Both conditions are stable under arbitrary
elementary operations on the live rows.
-/

@[expose] public section

namespace QatlibQuantumCircuits.CnotHoles23

open BinaryCircuit GraphCnot23 Matrix

variable {V H Q : Type*}

def Separated (P N : Mat Q) (x y : Q) : Prop := P y x = 0 ∧ N x y = 0

def active (e : Frame V H) (s : Finset V) := s.map (live e)

def Ready (e : Frame V H) (s : Finset V) (P N : Mat (V ⊕ H)) (x : V ⊕ H) : Prop :=
  ∀ y ∉ active e s, Separated P N x y

theorem live_mem (e : Frame V H) (s : Finset V) (j : V) : live e j ∈ active e s ↔ j ∈ s := by
  simp [active]

theorem saved_out (e : Frame V H) (s : Finset V) (h : H) : saved e h ∉ active e s := by
  simp [active,saved,live]

variable [DecidableEq V] [Fintype V]

theorem Fixed.left {A : Mat V} {i : V} (ha : Fixed A i) (P : Mat V) :
    (A * P) i = P i := by
  funext j
  exact (show (A*P) i j = (1*P) i j by simp only [mul_apply,ha.1]).trans (by rw [one_mul])

theorem Fixed.invert {A B : Mat V} {i : V} (ha : Fixed A i) (h₁ : A * B = 1)
    (h₂ : B * A = 1) : Fixed B i :=
  ⟨(ha.left B).symm.trans (congrArg (fun X : Mat V => X i) h₁),ha.2.inverse h₂⟩

omit [Fintype V] in
theorem Fixed.separated {P N : Mat V} {x y : V} (hp : Fixed P x) (hn : Fixed N x)
    (h : x ≠ y) : Separated P N x y := by
  rw [Separated,hp.2,hn.1,one_apply_ne h.symm,one_apply_ne h]
  exact ⟨rfl,rfl⟩

theorem Separated.update {P N A B : Mat V} {x y : V} (h : Separated P N x y)
    (ha : Fixed A y) (hb : Fixed B y) : Separated (A*P) (N*B) x y := by
  rw [Separated,ha.left,hb.2.mul_right]
  exact h

variable [DecidableEq H] [Fintype H]
variable {G : SimpleGraph V} {s : Finset V}

def action (e : Frame V H) (gs : List (Cnot V)) : Mat (V ⊕ H) :=
  extendRows e (circuitParity gs)

theorem action_append (e : Frame V H) (gs us : List (Cnot V)) :
    action e (gs++us) = action e us * action e gs := by
  rw [action,circuitParity_append,extend_mul]; rfl

theorem reverse_action (e : Frame V H) (gs : List (Cnot V)) :
    action e gs.reverse * action e gs = 1 ∧ action e gs * action e gs.reverse = 1 := by
  have h := circuitParity_rev_mul gs.reverse
  rw [List.reverse_reverse] at h
  simp only [action,← extend_mul,circuitParity_rev_mul,h,extend_one,and_self]

omit [Fintype H] in
theorem inactive_fixed (e : Frame V H) {gs : List (Cnot V)} (hg : OnEdges G s gs)
    {x : V ⊕ H} (hx : x ∉ active e s) : Fixed (action e gs) x := by
  obtain ⟨y,rfl⟩ := e.surjective x
  cases y with
  | inr h => exact saved_fixed _ _ _
  | inl i =>
    have hi : i ∉ s := fun h => hx ((live_mem e s i).mpr h)
    have hf : Isolated (1 : Mat V) s := fun _ _ => ⟨rfl,fun _ => rfl⟩
    have h := hg.preserve hf i hi
    rw [mul_one] at h
    exact live_fixed e h

/-- Both the forward and inverse tests are preserved after every allowed
update, even when the pivot itself is involved. -/
theorem ready_update {e : Frame V H} {P N : Mat (V ⊕ H)} {x : V ⊕ H}
    (h : Ready e s P N x) {gs : List (Cnot V)} (hg : OnEdges G s gs) :
    Ready e s (action e gs * P) (N * action e gs.reverse) x :=
  fun y hy => (h y hy).update (inactive_fixed e hg hy) (inactive_fixed e hg.reverse hy)

theorem ready_necessary {e : Frame V H} {P N : Mat (V ⊕ H)} {x : V ⊕ H}
    (h₁ : P*N = 1) (h₂ : N*P = 1) (hx : x ∈ active e s)
    {gs : List (Cnot V)} (hg : OnEdges G s gs) (hp : Fixed (action e gs * P) x) :
    Ready e s P N x := by
  have hn : Fixed (N * action e gs.reverse) x := hp.invert
    (by rw [Matrix.mul_assoc,← Matrix.mul_assoc P,h₁,one_mul,(reverse_action e gs).2])
    (by rw [Matrix.mul_assoc,← Matrix.mul_assoc (action e gs.reverse),(reverse_action e gs).1,one_mul,h₂])
  intro y hy
  have he := hp.separated hn (show x ≠ y from fun eq => hy (eq ▸ hx))
  rw [Separated,(inactive_fixed e hg hy).left,(inactive_fixed e hg.reverse hy).2.mul_right] at he
  exact he

end QatlibQuantumCircuits.CnotHoles23
