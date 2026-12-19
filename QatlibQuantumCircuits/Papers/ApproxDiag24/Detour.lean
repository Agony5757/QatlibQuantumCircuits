module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.Waypoint
public import QatlibQuantumCircuits.Papers.ApproxDiag24.Budget

/-!
# A strict local-choice obstruction with four CNOTs

Only a is a positive-weight neighbor at the initial vertex. Visiting it
prevents every four-CNOT closed tour from also visiting the heavier b,
even if the path is subsequently reordered. The route through c does
reach b and is strictly better.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ApproxDiag24.Detour

open BinaryCircuit CnotHoles23

abbrev Q := Fin 4
abbrev R := Mask Q
def a : R := ![1,1,0,0]
def b : R := ![1,0,1,1]
def c : R := ![1,0,1,0]
def path : List R := [atom 0,c,b]

def exampleAngles (s : R) : ℝ := if s = a then 1/10 else if s = b then 1/5 else 0

theorem local_choice : StepAt 0 (atom 0) a ∧
    ∀ s, StepAt 0 (atom 0) s → s ≠ a → |exampleAngles s| < |exampleAngles a| := by
  refine ⟨⟨1,by decide,by decide +kernel⟩,?_⟩
  intro s hs hn
  have he : s ≠ b := by
    intro hsb
    subst s
    have h := ((one_gate ..).mp hs).2
    exact (by decide +kernel : distance (atom 0) b ≠ 1) h
  norm_num [exampleAngles,hn,he]

theorem excluded {l : List R} (ha : a ∈ l) (h : charge 0 (atom 0) l ≤ 4) : b ∉ l := by
  intro hb
  have hn := (two_waypoints 0 ha hb).trans h
  exact (by decide +kernel : ¬distance (atom 0) a + distance a b + distance b (atom 0) ≤ 4) hn

theorem after_first {l : List R} (ha : a ∈ l) (h : charge 0 (atom 0) l ≤ 4) :
    loss exampleAngles (selectedRows l) = importance (1/5) := by
  have hb := excluded ha h
  apply single _ _ b
  funext i
  by_cases hi : i = b
  · subst i
    simp +decide [exampleAngles,restrict,selectedRows,hb]
  by_cases hj : i = a
  · subst i
    simp +decide [exampleAngles,restrict,selectedRows,ha]
  simp [exampleAngles,hi,hj,restrict]

theorem via_c : loss exampleAngles (selectedRows path) = importance (1/10) := by
  apply single _ _ a
  funext i
  by_cases hi : i = a
  · subst i
    simp +decide [exampleAngles,restrict,selectedRows,path]
  by_cases hj : i = b
  · subst i
    simp +decide [exampleAngles,restrict,selectedRows,path]
  simp [exampleAngles,hi,hj,restrict]

theorem route : Built (selectedRows path) (guide 0 (atom 0) path) ∧
    (cnotList (guide 0 (atom 0) path)).length = 4 := by
  obtain ⟨h,hc⟩ := guided (t := (0:Q)) (ys := path)
    (by unfold Compatible; decide +kernel) (by decide +kernel)
  exact ⟨h,hc.trans (by decide +kernel)⟩

theorem better {l : List R} (ha : a ∈ l) (h : charge 0 (atom 0) l ≤ 4) :
    afford 4 (selectedRows path) = true ∧
    loss exampleAngles (selectedRows path) < loss exampleAngles (selectedRows l) := by
  refine ⟨(budget_iff ..).mpr ⟨_,route.1,route.2.le⟩,?_⟩
  rw [via_c,after_first ha h]
  exact principal_strict (by norm_num) (by norm_num; linarith [Real.two_le_pi])

end QatlibQuantumCircuits.ApproxDiag24.Detour
