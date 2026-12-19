module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import QatlibQuantumCircuits.Concepts.BinaryCircuit.Cnot

/-!
# Extracting the parity matrix and phase polynomial of a CNOT/rotation circuit

Li et al., arXiv:2511.18770v1, §II.B, equations (1)–(3) and Figure 1.
Rotation angles are measured in turns, using the relative phase convention.
-/

@[expose] public section

namespace QatlibQuantumCircuits.Hopps25

open BinaryCircuit
open scoped Matrix

/-- A binary transvection or a single-wire relative phase rotation. -/
inductive Gate (V : Type*) where
  | cnot : Cnot V → Gate V
  | phase : V → ℝ → Gate V

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Accumulate θ turns of relative phase when the input bit is one. -/
def phaseBit (θ : ℝ) (b : ZMod 2) : ℝ :=
  if b = 1 then θ else 0

/-- Run the ordered circuit on a basis label carrying a running phase in turns. -/
noncomputable def run : List (Gate V) → ((V → ZMod 2) × ℝ) → ((V → ZMod 2) × ℝ)
  | [], s => s
  | .cnot g :: gs, (x, a) => run gs (g.parity *ᵥ x, a)
  | .phase i θ :: gs, (x, a) => run gs (x, a + phaseBit θ (x i))

/-- Each phase term carries the current coefficient row and the rotation angle. -/
abbrev PhaseTerm (V : Type*) := (V → ZMod 2) × ℝ

/-- Follow CNOT row updates and record the current row at every rotation. -/
def extract : List (Gate V) → Matrix V V (ZMod 2) →
    Matrix V V (ZMod 2) × List (PhaseTerm V)
  | [], A => (A, [])
  | .cnot g :: gs, A => extract gs (A.updateRow g.target (A g.target + A g.control))
  | .phase i θ :: gs, A =>
    let next := extract gs A
    (next.1, (A i, θ) :: next.2)

/-- Evaluate the weighted parity sum associated with recorded rotation rows. -/
noncomputable def evalTerms (ts : List (PhaseTerm V)) (x : V → ZMod 2) : ℝ :=
  (ts.map fun (r, θ) => phaseBit θ (r ⬝ᵥ x)).sum

/-- The extracted final parity and phase polynomial give the exact basis-label and relative-phase
action for every input and every initial parity matrix. -/
theorem extract_correct (gs : List (Gate V)) (A : Matrix V V (ZMod 2))
    (x : V → ZMod 2) (a : ℝ) :
    run gs (A *ᵥ x, a) = ((extract gs A).1 *ᵥ x, a + evalTerms (extract gs A).2 x) := by
  induction gs generalizing A a with
  | nil => simp [run, extract, evalTerms]
  | cons g gs ih =>
    cases g with
    | cnot g =>
      simp only [run, extract]
      rw [Matrix.mulVec_mulVec, Cnot.parity_mul]
      exact ih _ _
    | phase i θ =>
      simp only [run, extract]
      rw [ih]
      simp only [evalTerms, List.map_cons, List.sum_cons, add_assoc]
      rfl

/-- The selected edge and binary parity constraints of one serial CNOT-count time step.
The two implications for the target row are the XOR clauses in Eqs. (8)–(9), and other rows
obey the strengthened Eq. (10) including the active control. The exactly-one condition is the conjunction of Eqs. (11)–(12). -/
def SerialStep (G : SimpleGraph V) (enabled : V × V → Bool)
    (A B : Matrix V V (ZMod 2)) : Prop :=
  ∃ e : V × V, enabled e = true ∧ G.Adj e.1 e.2 ∧
    (∀ f, enabled f = true → f = e) ∧
    (∀ j, A e.1 j = 1 → B e.2 j ≠ A e.2 j) ∧
    (∀ j, A e.1 j = 0 → B e.2 j = A e.2 j) ∧
    (∀ i, i ≠ e.2 → ∀ j, B i j = A i j)

/-- A satisfying serial step decodes to a unique selected graph-edge CNOT whose parity action
on the input matrix is precisely the assigned output matrix. -/
theorem decode_serial_step {G : SimpleGraph V} {enabled : V × V → Bool}
    {A B : Matrix V V (ZMod 2)} (sat : SerialStep G enabled A B) :
    ∃ g : Cnot V, G.Adj g.control g.target ∧
      (∀ f, enabled f = true ↔ f = (g.control, g.target)) ∧ B = g.parity * A := by
  obtain ⟨⟨control, target⟩, active, edge, unique, toggle, keep, unchanged⟩ := sat
  refine ⟨⟨control, target, edge.ne⟩, edge, fun f => ⟨unique f, ?_⟩, ?_⟩
  · rintro rfl
    exact active
  · rw [Cnot.parity_mul]
    ext i j
    by_cases hi : i = target
    · subst i
      simp only [Matrix.updateRow_self, Pi.add_apply]
      have binary : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
      rcases binary (A control j) with h | h
      · simpa [h] using keep j h
      · have flip : ∀ a b : ZMod 2, b ≠ a → b = a + 1 := by decide
        simpa [h] using flip _ _ (toggle j h)
    · simpa [hi] using unchanged i hi j

end QatlibQuantumCircuits.Hopps25
