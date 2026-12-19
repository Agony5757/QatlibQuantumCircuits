module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.Exceptions

/-!
# Counting the diagonal phase grids covered by a finite circuit family

An approximating word, the subset of exceptional coordinates and their
exact grid indices identify each target. Elsewhere the half-chord balls
around distinct grid points are disjoint.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ApproxDiag24.Grid

open Finset

variable {ι W : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ}

def mark (s : Small ι) (v : ι → Fin q) : ExceptionList ι q := ⟨s,fun i => v i⟩

def read (u : ExceptionList ι q) (i : ι) : Option (Fin q) :=
  if h : i ∈ u.1.val then some (u.2 ⟨i,h⟩) else none

theorem read_mark {s : Small ι} {v : ι → Fin q} {i : ι} (h : i ∈ s.val) :
    read (mark s v) i = some (v i) := by simp [read,mark,h]

def Covers (D : W → ι → ℂ) (ε : ℝ) :=
  ∀ f : ι → ℝ, ∃ w, error (phase ∘ f) (D w) ≤ ε

variable [Fintype W]

theorem cover_count {D : W → ι → ℂ} {ε : ℝ} (he : 0 < ε)
    (hq : 0 < q) (hr : 4*ε < 1/(4*(q:ℝ))) (hc : Covers D ε) :
    q^Fintype.card ι ≤ Fintype.card W * (2^Fintype.card ι * q^(Fintype.card ι / 4)) := by
  choose w hw using fun v : ι → Fin q => hc (point ∘ v)
  let B (v : ι → Fin q) : Small ι :=
    ⟨bad ε (phase ∘ point ∘ v) (D (w v)),exceptional he (hw v)⟩
  let tag (v : ι → Fin q) := (w v,mark (B v) v)
  have hi : Function.Injective tag := by
    intro u v huv
    obtain ⟨hw',heq⟩ := Prod.mk.inj huv
    have hb : B u = B v := congrArg Sigma.fst heq
    funext i
    by_cases h : i ∈ (B u).val
    · have h' : i ∈ (B v).val := hb ▸ h
      have he' := congrArg (fun m => read m i) heq
      exact Option.some.inj ((read_mark h).symm.trans (he'.trans (read_mark h')))
    · have h' : i ∉ (B v).val := hb ▸ h
      have hg : ‖phase (point (u i)) - D (w u) i‖ / 2 ≤ 2*ε := good h
      rw [hw'] at hg
      exact one_value hr hg (good h')
  have ht := Fintype.card_le_of_injective tag hi
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_prod] at ht
  exact ht.trans (Nat.mul_le_mul_left _ (exception_count _ hq))

theorem exponent {b k N : ℕ} (hk : 4 ≤ k)
    (h : (2^k)^N ≤ (2:ℕ)^b * (2^N * (2^k)^(N/4))) :
    k*N ≤ 2*b := by
  rw [← pow_mul,← pow_mul,← pow_add,← pow_add] at h
  have he := (Nat.pow_le_pow_iff_right (by decide : (1:ℕ)<2)).mp h
  have h1 := Nat.mul_le_mul_right N hk
  have h2 := Nat.mul_le_mul_left k (show (N/4)*4 ≤ N by omega)
  nlinarith

end QatlibQuantumCircuits.ApproxDiag24.Grid
