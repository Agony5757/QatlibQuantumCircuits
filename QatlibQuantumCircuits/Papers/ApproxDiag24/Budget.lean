module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.Exact
public import QatlibQuantumCircuits.Papers.Hopps25.Queries

/-!
# A complete alternative to a local score search

The finite Boolean part decides whether a given support admits a closed
CNOT word of cost at most C. Minimization over the resulting finite set
uses the true joint error, with exact real comparisons as a mathematical
specification. Angles are retained from the original Walsh transform.
-/

@[expose] public section

namespace QatlibQuantumCircuits.ApproxDiag24

open CnotHoles23

variable {n : ℕ}

instance jobAdj (S : Finset (Mask (Fin n))) : DecidableRel (job S).graph.Adj :=
  inferInstanceAs (DecidableRel (⊤ : SimpleGraph (Fin n)).Adj)

def check (S : Finset (Mask (Fin n))) (ts : Hopps25.Assignment (Fin n)) : Bool :=
  decide (Hopps25.Valid ⊤ true 1 1 ts ∧ ∀ r ∈ S.erase 0, Hopps25.Seen 1 ts r)

theorem check_iff (S : Finset (Mask (Fin n))) (ts : Hopps25.Assignment (Fin n)) :
    check S ts = true ↔ Hopps25.Model (job S) true ts := by
  simp [check,Hopps25.Model,job,Hopps25.table]
  intro _
  constructor
  · rintro h _ _ x hn hx rfl rfl
    exact h x hn hx
  · exact fun h x hn hx => h x x x hn hx rfl rfl

def atCost (S : Finset (Mask (Fin n))) (k : ℕ) :=
  decide (∃ f : Fin k → Hopps25.Cell (Fin n), check S (List.ofFn f) = true)

theorem atCost_iff (S : Finset (Mask (Fin n))) (k : ℕ) :
    atCost S k = true ↔ Hopps25.firstTest (job S) true k = true := by
  simp only [atCost,Hopps25.firstTest,decide_eq_true_eq,Hopps25.checkBits_iff,check_iff]

def afford (C : ℕ) (S : Finset (Mask (Fin n))) :=
  decide (∃ k : Fin (C+1), atCost S k.val = true)

theorem afford_iff (C : ℕ) (S : Finset (Mask (Fin n))) :
    afford C S = true ↔ ∃ gs, Ready S gs ∧ gs.length ≤ C := by
  simp only [afford,decide_eq_true_eq,atCost_iff,Hopps25.firstTest_iff]
  constructor
  · rintro ⟨k,ls,h,he⟩
    exact ⟨ls.flatten,(accepts ..).mp h.2,
      he.le.trans (Nat.le_of_lt_succ k.isLt)⟩
  · rintro ⟨gs,h,hc⟩
    exact ⟨⟨gs.length,Nat.lt_succ_of_le hc⟩,Hopps25.singles gs,
      ((accepts ..).mpr h).serialize false, by simp [Hopps25.primary]⟩

theorem budget_iff (C : ℕ) (S : Finset (Mask (Fin n))) :
    afford C S = true ↔ ∃ w, Built S w ∧ (cnotList w).length ≤ C := by
  rw [afford_iff]
  constructor
  · rintro ⟨gs,h,hc⟩
    obtain ⟨w,rfl,hw⟩ := build h
    exact ⟨w,hw,hc⟩
  · rintro ⟨w,h,hc⟩
    exact ⟨_,(template_iff ..).mpr ⟨w,rfl,h.1⟩,hc⟩

theorem empty_affordable (C n : ℕ) : afford C (∅ : Finset (Mask (Fin n))) = true :=
  (afford_iff ..).mpr ⟨[],⟨rfl,by simp⟩,Nat.zero_le _⟩

def feasible (n C : ℕ) : Finset (Finset (Mask (Fin n))) :=
  Finset.univ.filter fun S => afford C S = true

theorem best_support (a : Angles (Fin n)) (C : ℕ) :
    ∃ S w, Built S w ∧ (cnotList w).length ≤ C ∧
      ∀ T, afford C T = true → loss a S ≤ loss a T := by
  have hn : (feasible n C).Nonempty := ⟨∅,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,empty_affordable C n⟩⟩
  obtain ⟨S,hS,hm⟩ := Finset.exists_min_image _ (loss a) hn
  obtain ⟨w,hw,hc⟩ := (budget_iff ..).mp (Finset.mem_filter.mp hS).2
  exact ⟨S,w,hw,hc,fun T hT => hm T (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hT⟩)⟩

theorem reaches_exact (a : Angles (Fin n)) {C : ℕ} (he : 2^n-2 ≤ C) :
    ∃ S w, Built S w ∧ (cnotList w).length ≤ C ∧ loss a S = 0 := by
  obtain ⟨w,hw,hb,_⟩ := exact_synthesis n
  exact ⟨_,w,hb,hw.le.trans he,by simp [loss,error_eq_zero]⟩

end QatlibQuantumCircuits.ApproxDiag24
