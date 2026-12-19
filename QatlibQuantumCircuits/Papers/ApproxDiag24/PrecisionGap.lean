module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.Stability
public import QatlibQuantumCircuits.Papers.ApproxDiag24.WorstCase

/-!
# A small-error regime with no worst-case CNOT saving

The metric here is the normalized half-Euclidean diagonal distance.
No restriction is made on the relationship between the candidate
rotation parameters and the target spectrum.
-/

@[expose] public section

namespace QatlibQuantumCircuits.ApproxDiag24

open BinaryCircuit CnotHoles23 Real
open Hopps25 (phaseSum records)

variable {n : ℕ} {H : Type*}

theorem close_requires_full {w : Word (Fin n) H} {δ θ : H → ℝ} {v : ℝ}
    {g : Angles (Fin n)} (h : Implements g w δ θ v)
    (he : error (phase ∘ g) (phase ∘ spike) < 1/(2:ℝ)^n) :
    Ready Finset.univ (cnotList w) := by
  obtain ⟨hp,hf⟩ := implementation_data h
  refine ⟨hp,fun s _ hs => ?_⟩
  by_contra hn
  have hm : ∀ p ∈ records w 1, s ≠ p.2 := by
    rintro ⟨a,r⟩ ha rfl
    exact hn (Hopps25.recorded_visit ha)
  have hh := signed_congr (f := fun x => 2*π*phaseSum δ θ (records w 1) x + v) hf s
  rw [signed_absent hs hm,phase_zero] at hh
  have hl := stable g spike s
  rw [← hh,spike_character,full_width,Nat.cast_pow,Nat.cast_ofNat] at hl
  have hc : ‖(1:ℂ)-(-1)‖ / 2 = 1 := by norm_num
  rw [hc,mul_comm] at hl
  exact he.not_ge ((div_le_iff₀ (by positivity : 0 < (2:ℝ)^n)).mpr hl)

theorem no_saving {w : Word (Fin n) H} {δ θ : H → ℝ} {v : ℝ}
    {g : Angles (Fin n)} (h : Implements g w δ θ v)
    (hc : (cnotList w).length < 2^n-2) :
    1/(2:ℝ)^n ≤ error (phase ∘ g) (phase ∘ spike) := by
  by_contra! he
  have hl := full_lower (close_requires_full h he)
  rw [Fintype.card_fin] at hl
  exact hc.not_ge hl

theorem sharp_approx {ε : ℝ} (h0 : 0 ≤ ε) (he : ε < 1/(2:ℝ)^n) :
    IsLeast {k | ∀ f : Angles (Fin n), ∃ (g : Angles (Fin n)) (w : Template n), ∃ δ θ v,
      Implements g w δ θ v ∧ error (phase ∘ g) (phase ∘ f) ≤ ε ∧
      (cnotList w).length ≤ k} (2^n-2) := by
  constructor
  · intro f
    obtain ⟨w,δ,θ,v,hw,hc⟩ := (sharp n).1 f
    exact ⟨f,w,δ,θ,v,hw,by rwa [(error_eq_zero ..).mpr rfl],hc⟩
  · intro k h
    obtain ⟨g,w,δ,θ,v,hw,hg,hc⟩ := h spike
    have hl := full_lower (close_requires_full hw (hg.trans_lt he))
    rw [Fintype.card_fin] at hl
    exact hl.trans hc

end QatlibQuantumCircuits.ApproxDiag24
