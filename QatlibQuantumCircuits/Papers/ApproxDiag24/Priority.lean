module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.PathStages

/-!
# Priority and a sequence of relaxation levels

Each accepted step grows by exactly one. Extension and fallback run
only if earlier alternatives have no admissible candidate.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ApproxDiag24.Path

variable {α : Type*} {R : α → α → Prop} {ok : List α → Prop}

abbrev Step (α : Type*) := List α → Option (List α)

def prefer (f g : Step α) (p : List α) := match f p with
  | some q => some q
  | none => g p

variable {f g : Step α}

theorem prefer_none (p : List α) : prefer f g p = none ↔ f p = none ∧ g p = none := by
  unfold prefer
  cases f p <;> simp

theorem preferred (p q : List α) :
    prefer f g p = some q ↔ f p = some q ∨ (f p = none ∧ g p = some q) := by
  unfold prefer
  cases f p <;> simp

theorem Progress.prefer (hf : Progress R ok f) (hg : Progress R ok g) :
    Progress R ok (Path.prefer f g) := by
  intro p q h ho he
  exact ((preferred ..).mp he).elim (hf p q h ho) (fun hn => hg p q h ho hn.2)

variable [Fintype α]

def adjusted (R : α → α → Prop) (ok : List α → Prop) (w : α → ℝ) (ε : ℝ)
    (fallback : List α → α → ℝ) : Step α :=
  let active := fun x => 1/2 - ε < w x
  prefer (choose (Append R) ok active (fun _ => w))
    (prefer (choose (Rotate R) ok active (fun _ => w))
      (choose (Append R) ok (fun _ => True) fallback))

theorem adjusted_progress (hr : ∀ {a b}, R a b → R b a) (w : α → ℝ) (ε : ℝ)
    (fallback : List α → α → ℝ) : Progress R ok (adjusted R ok w ε fallback) :=
  (choose_progress (append_legal R)).prefer
    ((choose_progress (rotation_legal hr)).prefer (choose_progress (append_legal R)))

theorem stuck (w : α → ℝ) (ε : ℝ) (fallback : List α → α → ℝ) (p : List α) :
    adjusted R ok w ε fallback p = none ↔
      (¬ ∃ x, candidates (Append R) ok (fun i => 1/2 - ε < w i) p x) ∧
      (¬ ∃ x, candidates (Rotate R) ok (fun i => 1/2 - ε < w i) p x) ∧
      (¬ ∃ x, candidates (Append R) ok (fun _ => True) p x) := by
  simp only [adjusted,prefer_none,choose_none]

omit [Fintype α] in
def rounds (limit : ℕ) : List (Step α) → List α → List α
  | [],p => p
  | f::fs,p => rounds limit fs (run f (limit - p.length) p)

omit [Fintype α] in
theorem rounds_sound (limit : ℕ) (ls : List (Step α)) (hl : ∀ f ∈ ls, Progress R ok f)
    (p : List α) (h : Valid R p) (ho : ok p) (hc : p.length ≤ limit) :
    let q := rounds limit ls p
    Valid R q ∧ ok q ∧ q.head? = p.head? ∧ p ⊆ q ∧ q.length ≤ limit := by
  induction ls generalizing p with
  | nil => exact ⟨h,ho,rfl,List.Subset.refl _,hc⟩
  | cons f fs ih =>
    have hg := run_outcome (hl f List.mem_cons_self) (limit-p.length) h ho
    have hm := hg.upper
    rw [Nat.add_sub_of_le hc] at hm
    obtain ⟨hv,ha,he,hs,hn⟩ := ih (fun g h => hl g (List.mem_cons_of_mem _ h)) _
      hg.valid hg.allowed hm
    exact ⟨hv,ha,he.trans hg.start,(fun {_} h' => hs (hg.keeps h')),hn⟩

end QatlibQuantumCircuits.ApproxDiag24.Path
