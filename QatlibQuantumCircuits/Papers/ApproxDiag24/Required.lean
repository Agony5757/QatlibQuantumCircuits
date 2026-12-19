module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.Program

/-!
# Detecting compulsory parity rows without choosing logarithm branches

Apply a signed product to all diagonal entries. For a nonzero index
absent from the visited rows, the corresponding product is one. This
test survives adding arbitrary multiples of 2π to the individual phases.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ApproxDiag24

open Matrix Real
open Hopps25 (phaseBit phaseSum evalTerms weight Record)

variable {V H : Type*} [Fintype V] [DecidableEq V]

def signedSum (s : Mask V) (f : Angles V) := ∑ x, chi s x * f x

theorem signed_const {s : Mask V} (hs : s ≠ 0) (c : ℝ) : signedSum s (fun _ => c) = 0 := by
  rw [signedSum,← Finset.sum_mul,balanced hs,zero_mul]

theorem signed_add (s : Mask V) (f g : Angles V) :
    signedSum s (fun x => f x + g x) = signedSum s f + signedSum s g := by
  simp only [signedSum,mul_add,Finset.sum_add_distrib]

theorem signed_scale (s : Mask V) (f : Angles V) (c : ℝ) :
    signedSum s (fun x => c * f x) = c * signedSum s f := by
  simp only [signedSum,Finset.mul_sum,mul_left_comm]

theorem signed_bit {s r : Mask V} (hs : s ≠ 0) (hn : s ≠ r) (u : ℝ) :
    signedSum s (fun x => phaseBit u (r ⬝ᵥ x)) = 0 := by
  have he : (fun x => phaseBit u (r ⬝ᵥ x)) = fun x => u/2 + (-(u/2)) * chi r x := by
    funext x
    rcases binary (r ⬝ᵥ x) with h|h <;> simp [phaseBit,chi,paritySign,h]
  rw [he,signed_add,signed_const hs,signed_scale]
  have h : signedSum s (chi r) = 0 := by simp [signedSum,orthogonal,hn]
  rw [h,mul_zero,zero_add]

theorem signed_terms {s : Mask V} (hs : s ≠ 0) {rs : List (Record V H)}
    (hn : ∀ p ∈ rs, s ≠ p.2) (θ : H → ℝ) :
    signedSum s (evalTerms (rs.map (weight θ))) = 0 := by
  induction rs with
  | nil => exact signed_const hs 0
  | cons p rs ih =>
    change signedSum s (fun x => phaseBit (θ p.1) (p.2 ⬝ᵥ x) +
      evalTerms (rs.map (weight θ)) x) = 0
    rw [signed_add,signed_bit hs (hn p List.mem_cons_self),zero_add]
    exact ih (fun p h => hn _ (List.mem_cons_of_mem _ h))

theorem signed_absent {s : Mask V} (hs : s ≠ 0) {rs : List (Record V H)}
    (hn : ∀ p ∈ rs, s ≠ p.2) (δ θ : H → ℝ) (v : ℝ) :
    signedSum s (fun x => 2*π*phaseSum δ θ rs x + v) = 0 := by
  rw [signed_add,signed_scale,signed_const hs]
  unfold phaseSum
  rw [signed_add,signed_const hs,signed_terms hs hn,zero_add,mul_zero,zero_add]

theorem phase_neg (a : ℝ) : phase (-a) = (phase a)⁻¹ := by
  simp [phase,Complex.exp_neg]

theorem signed_congr {f g : Angles V} (h : ∀ x, phase (f x) = phase (g x)) (s : Mask V) :
    phase (signedSum s f) = phase (signedSum s g) := by
  rw [signedSum,signedSum,phase_sum,phase_sum]
  apply Finset.prod_congr rfl
  intro x _
  rcases chi_cases s x with hx|hx <;> simp [hx,h,phase_neg]

def spike (x : Mask V) : ℝ := if x = 0 then π else 0

theorem spike_character (s : Mask V) : phase (signedSum s spike) = -1 := by
  have he : signedSum s spike = π := by simp [signedSum,spike,mul_ite,chi,paritySign]
  rw [he,phase_pi]

theorem required {rs : List (Record V H)} {δ θ : H → ℝ} {v : ℝ}
    (h : ∀ x, phase (2*π*phaseSum δ θ rs x + v) = phase (spike x)) (s : Mask V) (hs : s ≠ 0) :
    ∃ a, (a,s) ∈ rs := by
  by_contra hn
  have ht : ∀ p ∈ rs, s ≠ p.2 := by
    rintro ⟨a,r⟩ hp rfl
    exact hn ⟨a,hp⟩
  have hh := signed_congr (f := fun x => 2*π*phaseSum δ θ rs x + v) h s
  rw [signed_absent hs ht,phase_zero,spike_character] at hh
  norm_num at hh

end QatlibQuantumCircuits.ApproxDiag24
