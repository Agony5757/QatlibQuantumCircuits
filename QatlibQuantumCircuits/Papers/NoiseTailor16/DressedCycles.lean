module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! # Cancellation of randomized compiling corrections

Wallman and Emerson, arXiv:1512.01098v3, Figure 1 and Eq. (6).
-/

@[expose] public section

namespace QatlibQuantumCircuits.NoiseTailor16

/-- A dressed cycle applies the outgoing twirl and the inverse incoming twirl. -/
def dressed {G : Type*} [Group G] (incoming outgoing gate : G) : G :=
  outgoing * gate * incoming⁻¹

/-- The gates are listed in execution order alongside the outgoing twirl. -/
def dressedRun {G : Type*} [Group G] (incoming : G) : List (G × G) → G
  | [] => 1
  | (gate, outgoing) :: rest => dressedRun outgoing rest * dressed incoming outgoing gate

/-- The outgoing gauge after all the cycles, including the supplied boundary when empty. -/
def finalTwirl {G : Type*} (incoming : G) (cycles : List (G × G)) : G :=
  cycles.foldl (fun _ cycle => cycle.2) incoming

/-- Internal corrections cancel exactly, leaving only the two boundary gauges. -/
theorem dressed_run_telescopes {G : Type*} [Group G] (cycles : List (G × G)) (incoming : G) :
    dressedRun incoming cycles =
      finalTwirl incoming cycles * (cycles.reverse.map Prod.fst).prod * incoming⁻¹ := by
  induction cycles generalizing incoming with
  | nil => simp [dressedRun, finalTwirl]
  | cons cycle rest ih =>
    rcases cycle with ⟨gate, outgoing⟩
    simp [dressedRun, dressed, finalTwirl, ih, List.reverse_cons, mul_assoc]

/-- With identity boundary gauges, dressed and ideal gate words have equal denotations. -/
theorem dressed_run_preserves_ideal {G : Type*} [Group G] (cycles : List (G × G))
    (terminal : finalTwirl (1 : G) cycles = 1) :
    dressedRun (1 : G) cycles = (cycles.reverse.map Prod.fst).prod := by
  simp [dressed_run_telescopes, terminal]

end QatlibQuantumCircuits.NoiseTailor16
