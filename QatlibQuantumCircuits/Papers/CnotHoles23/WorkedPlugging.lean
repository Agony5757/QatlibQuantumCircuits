module

public import QatlibQuantumCircuits.Papers.CnotHoles23.Worked

/-!
# Comparing the original circuit to Figure 8 for every plugging map

The reversed operations on eight temporal wires give the reconnected
four-wire diagram. The lists of holes are different, so the older
ordered-fragment lemma cannot directly express this replacement.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.CnotHoles23.Example

open BinaryCircuit Check Matrix Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.PureStateMath

def pair (a : Cnot Q) : Q × Q := (a.control,a.target)

theorem pair_inj : Function.Injective pair := by
  rintro ⟨c,t,h⟩ ⟨d,u,k⟩ he
  simp [pair] at he
  obtain ⟨rfl,rfl⟩ := he
  rfl

/-- The actual reversed row word, including its order. -/
theorem reversed : temporal 1 rebuilt = (allMoves table).reverse := by
  apply List.map_injective_iff.mpr pair_inj
  decide +kernel

theorem full_output : parity rebuilt = parity original := by
  rw [parity,reversed,GreedyCnot22.reverse_synthesizes _ _ full_reduction]

theorem both_orders : Once original ∧ Once rebuilt ∧ names original ≠ names rebuilt ∧
    (∀ h, h ∈ names original ↔ h ∈ names rebuilt) := by
  unfold Once
  decide +kernel

theorem ports_match : finish 1 original = finish 1 rebuilt := by
  apply Equiv.ext
  decide +kernel

theorem replug (p : L → Local) :
    play p original = play p rebuilt :=
  replace_temporal both_orders.1 both_orders.2.1 both_orders.2.2.2 ports_match full_output.symm p

theorem run_figure8 (p : L → Local) (ψ : QState (Reg 4)) :
    Run 1 (physical p original) ψ = Run 1 (physical p rebuilt) ψ :=
  global_implementation both_orders.1 both_orders.2.1 both_orders.2.2.2 ports_match
    full_output.symm p ψ

theorem figure8_counts :
    (cnotList original).length = 13 ∧ (cnotList rebuilt).length = 12 ∧
    (cuts original).length = 4 ∧ (cuts rebuilt).length = 4 := by decide +kernel

theorem saves_one (p : L → Local) (hp : ∀ h, p h ∈ unitaryGroup F ℂ) :
    GateCount (physical p original) = GateCount (physical p rebuilt) + 1 := by
  rw [(physical_cost p hp original).2.2,(physical_cost p hp rebuilt).2.2]
  rfl

theorem pivot_order :
    table.dropLast.length = 7 ∧ table.length = 8 ∧
    (table.map Pivot.site).Nodup ∧ (∀ q, q ∈ table.map Pivot.site) ∧
    (allMoves table.dropLast) = allMoves table := by
  refine ⟨?_,?_,?_,?_,rfl⟩ <;> decide +kernel

end QatlibQuantumCircuits.CnotHoles23.Example
