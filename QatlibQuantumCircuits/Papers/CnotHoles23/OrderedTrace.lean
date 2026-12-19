module

public import QatlibQuantumCircuits.Papers.CnotHoles23.CompatibleFrame
public import QatlibQuantumCircuits.Papers.CnotHoles23.Physical
import Mathlib.Tactic.Ring

/-!
# Termination and cost with variable choices of extractible wires

The trace is built from the current temporal matrix and its current labels.
A bounded continuation exists at every connected healthy state. Correctness
of a completed trace does not assume the short pivot implementations.
-/

@[expose] public section

namespace QatlibQuantumCircuits.CnotHoles23.Frontier

open BinaryCircuit GraphCnot23

variable {V H : Type*} [DecidableEq V] [Fintype V] [DecidableEq H] [Fintype H]

inductive Trace (G : SimpleGraph V) : Frontier V H → Word V H → ℕ → Prop
  | done {d} (hz : d.size = 0) : Trace G d [] 0
  | turn {d i gs v m} (first : Allowed G d i gs)
      (tail : Trace G (d.next i gs) v m) : Trace G d (d.rebuild i gs v) (m+1)

variable {G : SimpleGraph V} {d : Frontier V H} {i : V} {gs : List (Cnot V)}
  {v w : Word V H} {m : ℕ}

theorem Allowed.healthy (f : Allowed G d i gs) (hd : d.Healthy) : (d.next i gs).Healthy :=
  hd.next f.present f.edges f.isolated

theorem step_size (f : Allowed G d i gs) (hd : d.Healthy) :
    (d.next i gs).size + 1 = d.size := hd.decrease f.present gs

theorem Trace.length_eq (t : Trace G d v m) (hd : d.Healthy) : m = d.size := by
  induction t with
  | done h => exact h.symm
  | turn f _ ih => rw [ih (f.healthy hd),step_size f hd]

omit [DecidableEq H] [DecidableEq V] [Fintype V] [Fintype H] in
theorem vertex_budget (n m : ℕ) (hn : 0 < n) :
    budget (n-1) m + 4*(n-1) ≤ budget n m := by
  cases n with
  | zero => contradiction
  | succ k =>
    simp only [budget,Nat.add_sub_cancel]
    have h : 2*k*(k-1) + 4*k = 2*(k+1)*k := by
      cases k with
      | zero => simp
      | succ k => rw [Nat.add_sub_cancel];ring
    have hb := Nat.mul_le_mul_left m (Nat.mul_le_mul_left 4 (Nat.sub_le k 1))
    omega

theorem step_budget (f : Allowed G d i gs) (hd : d.Healthy) :
    budget (d.next i gs).nodes.card (d.next i gs).holes.card + 4*(d.nodes.card-1) ≤
      budget d.nodes.card d.holes.card := by
  rw [Frontier.next,pop,show (d.transform gs).point i = d.point i from rfl]
  cases e : d.point i with
  | inl _ =>
    change budget (d.nodes.erase i).card _ + _ ≤ _
    rw [Finset.card_erase_of_mem f.present]
    exact vertex_budget _ _ (Finset.card_pos.mpr ⟨_,f.present⟩)
  | inr h =>
    change budget d.nodes.card (d.holes.erase h).card + _ ≤ _
    rw [budget,budget,Nat.add_assoc,← Nat.succ_mul,Nat.succ_eq_add_one,Finset.card_erase_add_one (hd.live_hole e)]

theorem complete (hd : d.Healthy) (hc : Linked G d.nodes) :
    ∃ v, Trace G d v d.size ∧ (cnotList v).length ≤ budget d.nodes.card d.holes.card := by
  induction n : d.size using Nat.strong_induction_on generalizing d with
  | h n ih =>
    by_cases hz : d.size = 0
    · rw [← n,hz]; exact ⟨[],.done hz,Nat.zero_le _⟩
    obtain ⟨i,gs,f,hb⟩ := hd.progress hc hz
    have he := step_size f hd
    obtain ⟨u,t,hl⟩ := ih (d.next i gs).size (by omega) (f.healthy hd) f.connected rfl
    rw [← n,← he]
    exact ⟨_,.turn f t,by rw [rebuild_gates,List.length_append,List.length_reverse]
                          exact (Nat.add_le_add hl hb).trans (step_budget f hd)⟩

/-- The prescribed first extraction may be arbitrary, subject to the
available-row and connectivity checks. No backtracking is required. -/
theorem continue_any (f : Allowed G d i gs) (hd : d.Healthy) :
    ∃ v, Trace G d (d.rebuild i gs v) d.size := by
  obtain ⟨v,t,_⟩ := complete (f.healthy hd) f.connected
  rw [← step_size f hd]
  exact ⟨v,.turn f t⟩

end QatlibQuantumCircuits.CnotHoles23.Frontier
