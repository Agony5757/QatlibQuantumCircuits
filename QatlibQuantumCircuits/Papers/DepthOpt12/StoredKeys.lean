module

public import QatlibQuantumCircuits.Papers.DepthOpt12.OrbitSearch

/-!
# Databases storing only the shallowest class representatives

Storing just one minimum-depth representative per orbit need not cover each
*exact* depth. The cumulative tables through a cap do have the required
coverage. Compact comparison keys may collide, so the final test still
compares the complete unitaries.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.DepthOpt12

open Matrix
open scoped ComplexConjugate

variable {G : Type*} [Group G]

def throughDepth (S : Set G) (d : ℕ) : Set G := {U | ∃ e ≤ d, U ∈ depthSet S e}

theorem through_iff (S : Set G) (d e : ℕ) (U : G) :
    U ∈ throughDepth S (d+e) ↔
      ∃ x ∈ throughDepth S d, ∃ y ∈ throughDepth S e, x*y = U := by
  constructor
  · rintro ⟨k,hk,h⟩
    have eq : min d k + (k - min d k) = k := Nat.add_sub_of_le (min_le_right _ _)
    have g := split_iff S (min d k) (k - min d k) U
    rw [eq] at g
    obtain ⟨x,hx,y,hy,he⟩ := g.mp h
    exact ⟨x,⟨_,min_le_left _ _,hx⟩,y,⟨_,by omega,hy⟩,by rw [← he,mul_inv_cancel_left]⟩
  · rintro ⟨x,⟨k,hk,hx⟩,y,⟨l,hl,hy⟩,rfl⟩
    exact ⟨_,Nat.add_le_add hk hl,(split_iff _ _ _ _).mpr ⟨x,hx,y,hy,inv_mul_cancel_left _ _⟩⟩

namespace Hardware

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- A stored entry that covers a word may have been found at a smaller depth. -/
def Stored (P : Set (Space W)) (d : ℕ) : Prop :=
  P ⊆ throughDepth (allowed (device W).catalogue) d ∧
    ∀ e ≤ d, ∀ x ∈ depthSet (allowed (device W).catalogue) e,
      ∃ p ∈ P, p ∈ throughDepth (allowed (device W).catalogue) e ∧ Orbit p x

private theorem expand_stored {P : Set (Space W)} {d : ℕ} (h : Stored P d)
    {p y : Space W} (hp : p ∈ P) (e : Image p y) :
    y ∈ throughDepth (allowed (device W).catalogue) d := by
  obtain ⟨k,hk,he⟩ := h.1 hp
  exact ⟨k,hk,image_mem he e⟩

/-- An exact test for existence up to phase in the combined depth budget.
The representatives of each half may come from any earlier database. -/
theorem stored_meet {P Q : Set (Space W)} {d e : ℕ} (hp : Stored P d) (hq : Stored Q e)
    (U : Space W) :
    (∃ V ∈ throughDepth (allowed (device W).catalogue) (d+e), SamePhase V U) ↔
    ∃ p ∈ P, ∃ q ∈ Q, ∃ x, Orbit p x ∧ Orbit q (x⁻¹ * U) := by
  constructor
  · rintro ⟨V,hv,hvu⟩
    obtain ⟨x,⟨k,hk,hx⟩,y,⟨l,hl,hy⟩,rfl⟩ := (through_iff _ _ _ _).mp hv
    obtain ⟨p,pp,_,pe⟩ := hp.2 k hk x hx
    obtain ⟨q,qq,_,z,qe,qz⟩ := hq.2 l hl y hy
    have hz := (SamePhase.refl x⁻¹).mul hvu
    rw [inv_mul_cancel_left] at hz
    exact ⟨p,pp,q,qq,x,pe,z,qe,qz.trans hz⟩
  · rintro ⟨p,pp,q,qq,x,⟨y,py,hy⟩,z,qz,hz⟩
    have h := hy.mul hz
    rw [mul_inv_cancel_left] at h
    exact ⟨y*z,(through_iff _ _ _ _).mpr
      ⟨y,expand_stored hp pp py,z,expand_stored hq qq qz,rfl⟩,h⟩

end Hardware

/-- The small probe matrix of §5, with no assumption of a collision-free key. -/
def probeKey {I J : Type*} [Fintype I] (v : J → I → ℂ) (U : Matrix I I ℂ) :
    Matrix J J ℂ := Matrix.of fun i j => (fun k => conj (v i k)) ⬝ᵥ (U *ᵥ v j)

/-- A deterministic key can reject different keys, but all candidate
equal-key rows have to undergo the exact final equality test. -/
theorem key_lookup {A K : Type*} [DecidableEq K] [DecidableEq A] (key : A → K)
    (xs : List A) (u : A) :
    ((xs.filter fun a => decide (key a = key u)).filter fun a => decide (a=u)) =
      xs.filter fun a => decide (a=u) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : a=u
    · subst a; simp [ih]
    · by_cases g : key a = key u <;> simp [h,g,ih]

/-- In particular exact symbolic probe keys need no probabilistic hypothesis. -/
theorem probe_lookup {I J : Type*} [Fintype I] (v : J → I → ℂ)
    [DecidableEq (Matrix J J ℂ)] [DecidableEq (Matrix I I ℂ)]
    (xs : List (Matrix I I ℂ)) (U : Matrix I I ℂ) :
    ((xs.filter fun A => decide (probeKey v A = probeKey v U)).filter fun A => decide (A=U)) =
      xs.filter fun A => decide (A=U) := key_lookup _ _ _

end QatlibQuantumCircuits.DepthOpt12
