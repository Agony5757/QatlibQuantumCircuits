module

public import QatlibQuantumCircuits.Papers.CnotHoles23.PortAction

/-!
# Splitting a finite sum at one hole

Unused ports are pinned to zero so that a fixed ambient name type can
serve the whole induction, including the empty circuit.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.CnotHoles23

open Matrix

variable {H : Type*} [Fintype H] [DecidableEq H]

/-- Split the sum into a choice of the bit at h and the remaining bits,
using a pinned slot on the inner right-hand side. -/
theorem split_sum (h : H) (f : F → Bits H → ℂ) (hf : ∀ c b, b h ≠ 0 → f c b = 0) :
    (∑ b : Bits H, f (b h) (Function.update b h 0)) = ∑ c : F, ∑ b, f c b := by
  let e := Equiv.piSplitAt h (fun _ => F)
  let Y := Bits {j : H // j ≠ h}
  have he (c : F) (u : Y) : e.symm (c,u) h = c :=
    congrArg Prod.fst (e.apply_symm_apply (c,u))
  have hu (c : F) (u : Y) : Function.update (e.symm (c,u)) h 0 = e.symm (0,u) := by
    apply e.injective
    rw [e.apply_symm_apply]
    have h₂ := congrArg Prod.snd (e.apply_symm_apply (c,u))
    apply Prod.ext
    · exact Function.update_self _ _ _
    · funext j
      exact (Function.update_of_ne j.property _ _).trans (congrFun h₂ j)
  rw [← e.symm.sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro c _
  rw [← e.symm.sum_comp (f c),Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro u _
  rw [he,hu,Finset.sum_eq_single (0:F)]
  · intro x _ hx
    exact hf _ _ (by rw [he];exact hx)
  · simp

/-- The two indices at each named hole are the new input and the saved
earlier output. -/
def weights (p : H → Local) (hs : List H) (a b : Bits H) : ℂ :=
  ∏ h, if h ∈ hs then p h (a h) (b h) else if b h = 0 then 1 else 0

theorem weight_missing (p : H → Local) (hs : List H) (a b : Bits H)
    {h : H} (hh : h ∉ hs) (hb : b h ≠ 0) : weights p hs a b = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_univ h)
  simp [hh,hb]

theorem weight_empty (p : H → Local) (a : Bits H) : weights p [] a 0 = 1 := by
  simp [weights]

theorem weight_insert (p : H → Local) (hs : List H) (a b : Bits H)
    {h : H} (hh : h ∉ hs) (c : F) :
    weights p (hs ++ [h]) (Function.update a h c) b =
      p h c (b h) * weights p hs a (Function.update b h 0) := by
  have he : p h c (b h) = ∏ j : H, if j = h then p h c (b h) else 1 := by simp
  unfold weights
  conv_rhs => lhs; rw [he]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  by_cases hj : j = h
  · subst j; simp [hh]
  · simp [hj]

end QatlibQuantumCircuits.CnotHoles23
