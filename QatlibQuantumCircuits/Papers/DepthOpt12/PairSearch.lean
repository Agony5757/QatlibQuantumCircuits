module

public import QatlibQuantumCircuits.Papers.DepthOpt12.PairProbe
public import QatlibQuantumCircuits.Papers.DepthOpt12.VerifyTable
import Mathlib.Tactic.FinCases

/-!
# Two-wire nonexistence certificates

Store occupied score buckets in the bits of a natural number. Both tables
are checked independently, including the denominator bound used by the
probe. The masks are formed from the right table without external data.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DepthOpt12.PairProbe

open Hardware Check

def alphabet2 : Word :=
  [⟨0,.h⟩,⟨0,.p⟩,⟨0,.pd⟩,⟨0,.t⟩,⟨0,.td⟩,
   ⟨1,.h⟩,⟨1,.p⟩,⟨1,.pd⟩,⟨1,.t⟩,⟨1,.td⟩,
   cx 0 1 (by decide),cx 1 0 (by decide)]

theorem covers (g : Instr (Fin 2)) : g ∈ alphabet2 := by
  obtain ⟨i,g⟩ := g
  cases g with
  | cx j =>
    obtain ⟨j,h⟩ := j
    fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | decide +revert
  | _ => fin_cases i <;> decide

def candidates (n : ℕ) := words (subsets alphabet2) n

def mask (m b : ℕ) : ℕ :=
  (candidates b).foldr (fun r bits => bits ||| (1 <<< bucket m r.flatten)) 0

def present (m b : ℕ) (w : Word) : Bool := (mask m b).testBit (bucket m w)

def cut (w : Word) (a b m : ℕ) : Bool :=
  (candidates b).all (fun r => decide (hcount r.flatten ≤ 8) && present m b r.flatten) &&
  (candidates a).all (fun l =>
    let v := dagger l.flatten ++ w
    decide (hcount v ≤ 8) && !present m b v)

def Minimum (M : Matrix (Register (Fin 2)) (Register (Fin 2)) ℂ) (d : ℕ) : Prop :=
  (∃ w : Word, (device (Fin 2)).Depth w d ∧ (value w).val = M) ∧
  ∀ u : Word, ∀ k, (device (Fin 2)).Depth u k → PhaseEquivalent M (value u).val → d ≤ k

theorem minimum {D : Diagram 2} {a b d m t : ℕ} {bill : Bill}
    (hd : D.Verified d t bill) (h : cut D.word a b m) (hsize : a+b+1 = d) :
    Minimum (matrix D) d := by
  simp only [cut,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  refine ⟨⟨D.word,hd.critical,rfl⟩,?_⟩
  intro u k hu he
  by_contra! hk
  have hcap : (device (Fin 2)).Depth u (a+b) :=
    fun v hv hc => (hu v hv hc).trans (by omega)
  apply excluded alphabet2 covers D.word a b (present m b) _ _ _ hcap he
  · intro l hl r hr e
    rw [present,present,bucket_eq m (h.2 l hl).1 (h.1 r hr).1 e]
  · exact List.all_eq_true.mpr fun l hl => (h.2 l hl).2
  · exact List.all_eq_true.mpr fun r hr => (h.1 r hr).2

end QatlibQuantumCircuits.DepthOpt12.PairProbe
