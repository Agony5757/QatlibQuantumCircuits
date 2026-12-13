module

public import Mathlib.Data.Bool.Basic

/-! # Triangular prefix-control gate and its inverse

arXiv:1306.1254v1, definition of the G-n gate and examples.
-/

@[expose] public section

namespace QatlibQuantumCircuits.UniversalGate13

/-- Each new wire is flipped if every earlier input wire (and incoming
prefix condition) is active. -/
def encode : Bool → List Bool → List Bool
  | _, [] => []
  | active, input :: rest =>
    Bool.xor input active :: encode (active && input) rest

/-- Recover input wires in order, so the original prefix condition is
available again at the start of each step. -/
def decode : Bool → List Bool → List Bool
  | _, [] => []
  | active, output :: rest =>
    let input := Bool.xor output active
    input :: decode (active && input) rest

/-- All input words are recovered by triangular prefix reconstruction. -/
theorem decode_encode (active : Bool) (input : List Bool) :
    decode active (encode active input) = input := by
  induction input generalizing active with
  | nil => rfl
  | cons first rest ih =>
    cases active <;> cases first <;> simp [encode, decode, ih]

/-- Re-encoding reconstructed words recovers arbitrary output words,
giving the other inverse direction for the source gate family. -/
theorem encode_decode (active : Bool) (output : List Bool) :
    encode active (decode active output) = output := by
  induction output generalizing active with
  | nil => rfl
  | cons first rest ih =>
    cases active <;> cases first <;> simp [encode, decode, ih]

end QatlibQuantumCircuits.UniversalGate13
