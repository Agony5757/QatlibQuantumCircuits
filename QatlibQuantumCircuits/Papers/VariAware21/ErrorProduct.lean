module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring

/-! Gate-fidelity products for directed SWAPs and a finite circuit prefix. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

@[expose] public section

namespace QatlibQuantumCircuits.VariAware21

/-- Product fidelity of the three CNOTs in a directed SWAP decomposition. -/
def swapFidelity (forward reverse : ℝ) : ℝ :=
  (1 - forward) * (1 - reverse) * (1 - forward)

/-- The difference between opposite directions in the three-CNOT model is the error gap times
the two direction-success factors. -/
theorem direction_gap (a b : ℝ) :
    swapFidelity a b - swapFidelity b a = (1 - a) * (1 - b) * (b - a) := by
  unfold swapFidelity
  ring

/-- A worst-error input bound yields the exact finite power lower bound on a list of gate
fidelities. -/
theorem fidelity_floor (errors : List ℝ) (maxError : ℝ) (hm : maxError ≤ 1)
    (h : ∀ e ∈ errors, e ≤ maxError) :
    (1 - maxError) ^ errors.length ≤ (errors.map fun e => 1 - e).prod := by
  induction errors with
  | nil => simp
  | cons e rest ih =>
    have he := h e List.mem_cons_self
    have hrest : ∀ r ∈ rest, r ≤ maxError := fun r hr => h r (List.mem_cons_of_mem _ hr)
    simp only [List.length_cons, List.map_cons, List.prod_cons, pow_succ']
    apply mul_le_mul (sub_le_sub_left he 1) (ih hrest)
    · exact pow_nonneg (sub_nonneg.mpr hm) _
    · exact sub_nonneg.mpr (he.trans hm)

end QatlibQuantumCircuits.VariAware21
