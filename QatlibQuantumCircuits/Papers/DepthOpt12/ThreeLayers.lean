module

public import QatlibQuantumCircuits.Papers.DepthOpt12.ExactSample
import Mathlib.Tactic.FinCases

/-!
# Exact layer and uncompressed storage counts for §5

There are 21 instructions on three labelled wires. Taking compatible
subsets includes the empty, all-idle choice. We certify distinct operators
using three exact amplitudes of the image of one integer vector.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DepthOpt12.Three

open Hardware Check Qatlib.Foundations.PureStateMath

abbrev Word := List (Instr (Fin 3))

def localChoices (i : Fin 3) : Word := [⟨i,.h⟩,⟨i,.p⟩,⟨i,.pd⟩,⟨i,.t⟩,⟨i,.td⟩]

def letters : Word :=
  localChoices 0 ++ localChoices 1 ++ localChoices 2 ++
  [cx 0 1 (by decide),cx 0 2 (by decide),cx 1 0 (by decide),
    cx 1 2 (by decide),cx 2 0 (by decide),cx 2 1 (by decide)]

theorem covers (g : Instr (Fin 3)) : g ∈ letters := by
  obtain ⟨i,g⟩ := g
  cases g with
  | cx j =>
    obtain ⟨j,h⟩ := j
    fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | decide +revert
  | _ => fin_cases i <;> decide

def layers := subsets letters

theorem syntactic : layers.length = 252 := by decide +kernel

theorem at_most_three : layers.all (fun w => decide (hcount w ≤ 3)) := by decide +kernel

def sample (x : Reg 3) : Q :=
  ⟨(1+4*(x 0).toNat+2*(x 1).toNat+(x 2).toNat)^2,0,0,0⟩

def project (q : Q) : ℤ := q.a + 11*q.b + 121*q.c + 1331*q.d

def label (w : Word) : ℕ :=
  let s := fun x => project (probe 3 sample x w)
  (s ![true,false,false] + 1613*s ![false,true,false] +
    1613^2*s ![false,false,true]) % (1000003 : ℤ) |>.toNat

theorem label_of_eq (u : Word) (hu : u ∈ layers) (v : Word) (hv : v ∈ layers)
    (e : value u = value v) : label u = label v := by
  have h (w : Word) (hw : w ∈ layers) : hcount w ≤ 3 :=
    of_decide_eq_true (List.all_eq_true.mp at_most_three w hw)
  have f (x : Reg 3) := probe_eq 3 sample x (h u hu) (h v hv) e
  simp only [label,f]

set_option maxHeartbeats 1600000 in
theorem separate : (layers.map label).Nodup := by decide +kernel

theorem distinct : (layers.map value).Nodup :=
  distinguish value label label_of_eq separate

open scoped Classical in
/-- The alphabet of padded parallel steps has 252 distinct unitaries. -/
theorem layer_count : (insert 1 (device (Fin 3)).catalogue.toFinset).card = 252 := by
  rw [← padded_layers letters covers,← show layers = subsets letters from rfl,List.toFinset_card_of_nodup distinct,List.length_map]
  exact syntactic

/-- The extrapolation counts descriptions before discarding repeated
products. Five 32-bit words are charged for each of the 64 entries. -/
theorem raw_storage :
    let N := Fintype.card (Fin 5 → Fin layers.length)
    N = 1016255020032 ∧ 10^12 < N ∧ 10^15 < N * 64 * 5 * 4 := by
  simp only [Fintype.card_fun,Fintype.card_fin,syntactic]
  decide

end QatlibQuantumCircuits.DepthOpt12.Three
