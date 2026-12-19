module

public import QatlibQuantumCircuits.Papers.DepthOpt12.Relabel
public import Mathlib.Data.List.FinRange

/-!
# Many distinct layers from a single two-wire gate kind

On 2n wires, match each of n different controls to its own target in the
other half. The n! perfect matchings give n! different complex operators
already using just CNOT. Their labels are recovered from one-hot queries.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.DepthOpt12.Hardware

open Matrix Qatlib.Foundations.PureStateMath ExactCT14.CT

variable {W : Type*}

def cx (c t : W) (ne : c ≠ t) : Instr W := ⟨t,.cx ⟨c,ne⟩⟩

variable [DecidableEq W]

/-- Pull back an amplitude index by a single CNOT. -/
def bitStep (c t : W) (x : Register W) := Function.update x t (x t ^^ x c)

theorem cx_action [Fintype W] (c t : W) (ne : c ≠ t) (ψ : QState (Register W)) (x : Register W) :
    ApplyGate (gate (cx c t ne)).val ψ x = ψ (bitStep c t x) := by
  rw [gate_at]
  exact congrFun (x_apply (x c) (fun b => ψ (Function.update x t b))) (x t)

abbrev Ports (n : ℕ) := Fin n ⊕ Fin n

variable {n : ℕ}

/-- Directed matching using the first block for controls. -/
def link (p : Equiv.Perm (Fin n)) (i : Fin n) : Instr (Ports n) :=
  cx (.inl i) (.inr (p i)) (by simp)

def links (p : Equiv.Perm (Fin n)) := (List.finRange n).map (link p)

theorem matching_layer (hn : 0 < n) (p : Equiv.Perm (Fin n)) :
    (device (Ports n)).Layer (links p) := by
  constructor
  · intro he
    have e := congrArg List.length he
    simp [links] at e
    omega
  · rw [links,List.pairwise_map]
    apply (List.nodup_finRange n).pairwise_of_forall_ne
    intro a _ b _ hab
    change Disjoint (footprint (link p a)) (footprint (link p b))
    simp [footprint,link,cx,Ne.symm hab]

def tick (p : Equiv.Perm (Fin n)) (x : Register (Ports n)) (i : Fin n) :=
  bitStep (Sum.inl i) (.inr (p i)) x

theorem matching_action (p : Equiv.Perm (Fin n)) (l : List (Fin n))
    (ψ : QState (Register (Ports n))) (x : Register (Ports n)) :
    ApplyGate (value (l.map (link p))).val ψ x = ψ (l.foldl (tick p) x) := by
  induction l generalizing x with
  | nil => simp [ApplyGate]
  | cons i l ih =>
    rw [List.map_cons,product_cons]
    change ApplyGate ((gate (link p i)).val * (value (l.map (link p))).val) _ _ = _
    rw [applyGate_mul,link,cx_action,ih]
    rfl

theorem right_bit (p : Equiv.Perm (Fin n)) (l : List (Fin n)) (h : l.Nodup)
    (x : Register (Ports n)) (i : Fin n) :
    l.foldl (tick p) x (.inr (p i)) =
      if i ∈ l then x (.inr (p i)) ^^ x (.inl i) else x (.inr (p i)) := by
  induction l generalizing x with
  | nil => simp
  | cons j l ih =>
    obtain ⟨hne,hn⟩ := List.nodup_cons.mp h
    rw [List.foldl_cons,ih hn]
    by_cases he : i=j
    · subst j; simp [tick,bitStep,hne]
    · simp [tick,bitStep,he]

/-- Two matching permutations giving equal unitaries agree on every wire. -/
theorem matching_injective (n : ℕ) :
    Function.Injective (fun p : Equiv.Perm (Fin n) => value (links p)) := by
  intro p q h
  apply Equiv.ext
  intro i
  let j := q.symm (p i)
  have eq : q j = p i := q.apply_symm_apply _
  let x : Register (Ports n) := fun b => decide (b = .inl i)
  let ψ : QState (Register (Ports n)) := fun y => if y (.inr (p i)) then 1 else 0
  have e := congrArg (fun u : Space (Ports n) => ApplyGate u.val ψ x) h
  change ApplyGate (value ((List.finRange n).map (link p))).val ψ x =
    ApplyGate (value ((List.finRange n).map (link q))).val ψ x at e
  rw [matching_action,matching_action] at e
  have r := right_bit q _ (List.nodup_finRange n) x j
  rw [eq] at r
  by_cases hij : j = i
  · exact eq.symm.trans (congrArg q hij)
  · unfold ψ at e
    rw [right_bit p _ (List.nodup_finRange n),r] at e
    simp [x,hij] at e

/-- At least n! distinct *unitary* layers, even after deduplication. -/
theorem factorial_layers (hn : 0 < n) :
    n.factorial ≤ (device (Ports n)).catalogue.length := by
  classical
  let L := (device (Ports n)).catalogue
  have e : Set.range (fun p : Equiv.Perm (Fin n) => value (links p)) ⊆ (↑L.toFinset : Set _) := by
    rintro _ ⟨p,rfl⟩
    exact List.mem_toFinset.mpr (((device (Ports n)).catalogue_ok _).mpr
      ⟨_,matching_layer hn p,rfl⟩)
  have h := Set.ncard_le_ncard e
  rw [Set.ncard_range_of_injective (matching_injective n), Nat.card_eq_fintype_card,
    Fintype.card_perm,Fintype.card_fin,Set.ncard_coe_finset] at h
  exact h.trans L.toFinset_card_le

end QatlibQuantumCircuits.DepthOpt12.Hardware
