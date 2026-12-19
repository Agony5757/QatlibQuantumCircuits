module

public import QatlibQuantumCircuits.Papers.CnotHoles23.Contraction

/-!
# Algorithm 3 on a fixed temporal register

At a named cut, the predecessor wire goes into the port carrying the name
and the fresh temporal input becomes the new endpoint. At a CNOT only the
current endpoints are addressed. The register type is the disjoint union
of the logical wires and the hole names.
-/

@[expose] public section

namespace QatlibQuantumCircuits.CnotHoles23

open BinaryCircuit Matrix

abbrev Frame (V H : Type*) := Equiv.Perm (V ⊕ H)

variable {V H : Type*}

def live (e : Frame V H) : V ↪ V ⊕ H :=
  ⟨fun i => e (.inl i),e.injective.comp Sum.inl_injective⟩

def saved (e : Frame V H) (h : H) : V ⊕ H := e (.inr h)

def address (e : Frame V H) (g : Cnot V) : Cnot (V ⊕ H) :=
  ⟨live e g.control,live e g.target,(live e).injective.ne g.distinct⟩

def readPorts (e : Frame V H) (x : Bits (V ⊕ H)) : Ports V H :=
  (x ∘ live e, x ∘ saved e)

def placeBits (e : Frame V H) (z : Ports V H) : Bits (V ⊕ H) :=
  Sum.elim z.1 z.2 ∘ e.symm

@[simp] theorem read_place (e : Frame V H) (z : Ports V H) :
    readPorts e (placeBits e z) = z := by
  apply Prod.ext <;> funext i <;> simp [readPorts,placeBits,live,saved]

@[simp] theorem place_read (e : Frame V H) (x : Bits (V ⊕ H)) :
    placeBits e (readPorts e x) = x := by
  funext i
  obtain ⟨i,rfl⟩ := e.surjective i
  cases i <;> simp [placeBits,readPorts,live,saved]

theorem read_injective (e : Frame V H) : Function.Injective (readPorts e) :=
  (show Function.LeftInverse (placeBits e) (readPorts e) from place_read e).injective

variable [DecidableEq V] [DecidableEq H]

def advance (e : Frame V H) (i : V) (h : H) : Frame V H :=
  (Equiv.swap (Sum.inl i) (.inr h)).trans e

theorem live_advance (e : Frame V H) (i j : V) (h : H) :
    live (advance e i h) j = if j=i then saved e h else live e j := by
  by_cases he : j=i
  · subst j; simp [advance,live,saved]
  · simp [advance,live,he,Equiv.swap_apply_def]

theorem saved_advance (e : Frame V H) (i : V) (h k : H) :
    saved (advance e i h) k = if k=h then live e i else saved e k := by
  by_cases he : k=h
  · subst k; simp [advance,live,saved]
  · simp [advance,saved,he,Equiv.swap_apply_def]

def finish (e : Frame V H) : Word V H → Frame V H
  | [] => e
  | .cx _ :: w => finish e w
  | .hole i h :: w => finish (advance e i h) w

def temporal (e : Frame V H) : Word V H → List (Cnot (V ⊕ H))
  | [] => []
  | .cx g :: w => address e g :: temporal e w
  | .hole i h :: w => temporal (advance e i h) w

@[simp] theorem finish_append (e : Frame V H) (w v : Word V H) :
    finish e (w++v) = finish (finish e w) v := by
  induction w generalizing e with
  | nil => rfl
  | cons a w ih => cases a <;> simp [finish,ih]

theorem temporal_append (e : Frame V H) (w v : Word V H) :
    temporal e (w++v) = temporal e w ++ temporal (finish e w) v := by
  induction w generalizing e with
  | nil => rfl
  | cons a w ih => cases a <;> simp [finish,temporal,ih]

theorem temporal_count (e : Frame V H) (w : Word V H) :
    (temporal e w).length = (cnotList w).length := by
  induction w generalizing e with
  | nil => rfl
  | cons a w ih => cases a <;> simp [temporal,ih,cnotList]

theorem fresh_port (e : Frame V H) (w : Word V H) {h : H} (hh : h ∉ names w) :
    saved (finish e w) h = saved e h := by
  induction w generalizing e with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | cx g => exact ih e hh
    | hole i k =>
      have he : h ≠ k ∧ h ∉ names w := by simpa [names,cuts] using hh
      rw [finish,ih _ he.2,saved_advance,ite_eq_right he.1]

theorem read_advance (e : Frame V H) (i : V) (h : H) (x : Bits (V ⊕ H)) :
    readPorts (advance e i h) x = exchange i h (readPorts e x) := by
  apply Prod.ext <;> funext j <;>
    simp [readPorts,exchange,live_advance,saved_advance,Function.update_apply,apply_ite x]

theorem exchange_twice (i : V) (h : H) : Function.Involutive (exchange i h) := by
  intro z
  simp [exchange]

theorem read_toggle (e : Frame V H) (g : Cnot V) (x : Bits (V ⊕ H)) :
    readPorts e (toggle (address e g) x) = move (.cx g) (readPorts e x) := by
  apply Prod.ext
  · funext i
    simp [move,readPorts,address,toggle,Function.update_apply]
  · funext h
    simp [move,readPorts,address,toggle,saved,live]

end QatlibQuantumCircuits.CnotHoles23
