module

public import QatlibQuantumCircuits.Papers.DepthOpt12.ThreeLayers
import Mathlib.Data.List.Nodup

/-!
# Padded steps versus nonempty layers

The all-idle choice is necessary for the printed count 252. Requiring that
a layer have critical path length exactly one removes a single operator
and puts the raw depth-five count just below one trillion.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.DepthOpt12.Three

open Hardware
open scoped Classical

theorem no_identity : (1 : Space (Fin 3)) ∉ (device (Fin 3)).catalogue.toFinset := by
  intro h
  obtain ⟨u,hu,e⟩ := ((device (Fin 3)).catalogue_ok _).mp (List.mem_toFinset.mp h)
  obtain ⟨w,hw,hp⟩ := subsets_cover letters u (fun g _ => covers g) hu.2
  have he : value w = value [] := (same_layer hu.2 hp).symm.trans e
  have hm : ([] : Word) ∈ layers := by decide +kernel
  have hw' : w = [] := List.inj_on_of_nodup_map distinct hw hm he
  exact hu.1 (List.length_eq_zero_iff.mp (hp.length_eq.trans (by rw [hw'];rfl)))

theorem nonempty_count : (device (Fin 3)).catalogue.length = 251 := by
  have h := layer_count
  rw [Finset.card_insert_of_notMem no_identity,
    List.toFinset_card_of_nodup (device (Fin 3)).catalogue_nodup] at h
  omega

theorem nonempty_storage :
    let N := (device (Fin 3)).catalogue.length ^ 5
    N = 996250626251 ∧ N < 10^12 ∧ 10^15 < N * 64 * 5 * 4 := by
  rw [nonempty_count]
  decide

end QatlibQuantumCircuits.DepthOpt12.Three
