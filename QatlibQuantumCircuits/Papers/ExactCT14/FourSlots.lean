module

public import QatlibQuantumCircuits.Papers.ExactCT14.FullMove
public import QatlibQuantumCircuits.Papers.ExactCT14.IntegralUnitary
public import Mathlib.Data.Fintype.EquivFin

/-!
# Restriction to the genuine indices

Only the residue array is padded. Its zero lines cannot be selected as active
indices. In particular no extra physical dimension or qubit enters a reduction.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ExactCT14.Four

open Matrix

variable {ι : Type*}

/-- Embed an array and fill unused positions with zero digits. -/
def pad (e : ι ↪ S) (r : ι → ι → Digits) : Residues :=
  Function.extend e (fun i => Function.extend e (r i) (fun _ => ⟨0,0,0⟩))
    (fun _ _ => ⟨0,0,0⟩)

variable {e : ι ↪ S} {r : ι → ι → Digits}

@[simp] theorem pad_at (e : ι ↪ S) (r : ι → ι → Digits) (i j : ι) :
    pad e r (e i) (e j) = r i j := by
  unfold pad
  rw [e.injective.extend_apply, e.injective.extend_apply]

theorem pad_row {x : S} (hx : x ∉ Set.range e) (r : ι → ι → Digits) (y : S) :
    pad e r x y = ⟨0,0,0⟩ := by
  unfold pad
  rw [Function.extend_apply' _ _ _ hx]

theorem pad_col {y : S} (hy : y ∉ Set.range e) (r : ι → ι → Digits) (x : S) :
    pad e r x y = ⟨0,0,0⟩ := by
  by_cases hx : x ∈ Set.range e
  · obtain ⟨a,rfl⟩ := hx
    unfold pad
    rw [e.injective.extend_apply, Function.extend_apply' _ _ _ hy]
  · exact pad_row hx r y

theorem pad_transpose (e : ι ↪ S) (r : ι → ι → Digits) :
    pad e (Function.swap r) = Function.swap (pad e r) := by
  funext x y
  change pad e _ x y = pad e r y x
  by_cases hx : x ∈ Set.range e
  · by_cases hy : y ∈ Set.range e
    · obtain ⟨a,rfl⟩ := hx
      obtain ⟨b,rfl⟩ := hy
      rw [pad_at,pad_at]
    · rw [pad_col hy,pad_row hy]
  · rw [pad_row hx,pad_col hx]

/-- A nonzero leading digit certifies a genuine row. -/
theorem active_row {x y : S} (h : (pad e r x y).a = 1) : ∃ i, e i = x := by
  by_contra hn
  rw [pad_row (show x ∉ Set.range e from hn)] at h
  exact zero_ne_one h

variable [Fintype ι]

private theorem sum_pad (e : ι ↪ S) (r : ι → ι → Digits) (i j : ι)
    (f : Digits → Digits → F) (z : f ⟨0,0,0⟩ ⟨0,0,0⟩ = 0) :
    ∑ l, f (pad e r (e i) l) (pad e r (e j) l) = ∑ l, f (r i l) (r j l) := by
  symm
  refine Fintype.sum_of_injective e e.injective _ _ ?_ (fun l => by rw [pad_at,pad_at])
  intro k hk
  rw [pad_col hk,pad_col hk,z]

theorem pad_orthogonal (e : ι ↪ S) (h : Orthogonal r) : Orthogonal (pad e r) := by
  intro x y
  by_cases hx : x ∈ Set.range e
  · by_cases hy : y ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hx
      obtain ⟨j,rfl⟩ := hy
      exact ⟨(sum_pad e r i j (fun u v => u.a*v.a) rfl).trans (h i j).1,
        (sum_pad e r i j (fun u v => u.a*v.b+u.b*v.a) rfl).trans (h i j).2.1,
        (sum_pad e r i j (fun u v => u.a*v.c+u.b*v.b+(u.b+u.c)*v.a) rfl).trans
          (h i j).2.2⟩
    · simp [pad_row hy]
  · simp [pad_row hx]

/-- Every index set in the theorem embeds in the four slots. -/
theorem slots (h : Fintype.card ι ≤ 4) : Nonempty (ι ↪ S) :=
  Function.Embedding.nonempty_of_card_le (by simpa [S] using h)

variable [DecidableEq ι] {U : Matrix ι ι ℂ} {k : ℕ}

theorem conditions_of_unitary (e : ι ↪ S) (hu : U ∈ unitaryGroup ι ℂ)
    (h : HasExp k U) (hk : 2 ≤ k) : Conditions (pad e (digits k U)) := by
  refine ⟨pad_orthogonal e (orthogonal_digits hu h hk),?_⟩
  rw [← pad_transpose]
  exact pad_orthogonal e (orthogonal_digits (transpose_mem_unitaryGroup_iff.mpr hu) h.transpose hk)

omit [Fintype ι] [DecidableEq ι] in
/-- The least positive exponent has a nonzero padded leading matrix. -/
theorem leading_ne (e : ι ↪ S) (h : LeastExp k U) (hk : 0 < k) :
    ¬ ∀ i j, (pad e (digits k U) i j).a = 0 := by
  intro hz
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have he := lower_all h.1 (fun i j => by simpa only [pad_at] using hz (e i) (e j))
  exact Nat.not_succ_le_self _ (h.2 _ he)

/-- The four-dimensional list of §3.7, including transpose. -/
theorem unitary_shapes (e : ι ↪ S) (hu : U ∈ unitaryGroup ι ℂ)
    (h : LeastExp k U) (hk : 0 < k) : ∃ s, Fits (low (pad e (digits k U))) s := by
  have g := conditions_of_unitary e hu h.1 (by have := h.ne_one hu; omega)
  exact classify g.even g.transpose.even (leading_ne e h hk)

/-- The only possible nonzero pattern for dimensions two and three. -/
theorem unitary_small (e : ι ↪ S) (hu : U ∈ unitaryGroup ι ℂ)
    (h : LeastExp k U) (hk : 0 < k) (hd : Fintype.card ι < 4) :
    Fits (low (pad e (digits k U))) .small := by
  have g := conditions_of_unitary e hu h.1 (by have := h.ne_one hu; omega)
  have hm : ¬ Function.Surjective e := by
    intro hs
    have := Fintype.card_le_of_surjective e hs
    simp only [S, Fintype.card_fin] at this
    omega
  unfold Function.Surjective at hm
  push Not at hm
  obtain ⟨x,hx⟩ := hm
  have hx' : x ∉ Set.range e := fun ⟨i,hi⟩ => hx i hi
  apply classify_small g.even g.transpose.even (leading_ne e h hk)
  · exact ⟨x,fun j => by unfold low; rw [pad_row hx']⟩
  · exact ⟨x,fun i => by unfold low; rw [pad_col hx']⟩

end QatlibQuantumCircuits.ExactCT14.Four
