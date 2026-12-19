module

public import QatlibQuantumCircuits.Papers.DepthOpt12.SortedTables

/-!
# Linear work after sorting both halves

For each comparison at least one record is consumed. A discarded head is
strictly smaller than every remaining key on the opposite side. This proves
completeness even when several half words have the same unitary.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DepthOpt12.Ordered

variable {G : Type*} [LinearOrder G]

abbrev Hit (G : Type*) := List G × List G

/-- The two original payloads of an equal-key pair. -/
def Matches (xs ys : List (Record G)) (z : Hit G) :=
  ∃ k : G, (k,z.1) ∈ xs ∧ (k,z.2) ∈ ys

/-- Ordered intersection with its count of head comparisons. -/
def join : List (Record G) → List (Record G) → Option (Hit G) × ℕ
  | [], _ | _::_, [] => (none,0)
  | a::xs, b::ys =>
    if a.1 < b.1 then
      let next := join xs (b::ys)
      (next.1,next.2+1)
    else if b.1 < a.1 then
      let next := join (a::xs) ys
      (next.1,next.2+2)
    else (some (a.2,b.2),2)
termination_by xs ys => xs.length + ys.length

abbrev Sorted (xs : List (Record G)) := xs.Pairwise (fun a b => a.1 ≤ b.1)

private theorem discard {a b : Record G} {ys : List (Record G)}
    (h : a.1 < b.1) (hs : Sorted (b::ys)) (w : List G) :
    (a.1,w) ∉ b::ys := by
  intro he
  rcases List.mem_cons.mp he with e|e
  · have hb := congrArg Prod.fst e
    exact (ne_of_lt h) hb
  · exact (not_le_of_gt h) ((List.pairwise_cons.mp hs).1 (a.1,w) e)

theorem join_spec (xs ys : List (Record G)) (hx : Sorted xs) (hy : Sorted ys) :
    (join xs ys).2 ≤ 2*(xs.length+ys.length) ∧
    (∀ z, (join xs ys).1 = some z → Matches xs ys z) ∧
    ((join xs ys).1 = none → ∀ z, ¬ Matches xs ys z) := by
  induction xs generalizing ys with
  | nil => simp [join,Matches]
  | cons a xs ih =>
    induction ys with
    | nil => simp [join,Matches]
    | cons b ys inner =>
      rw [join]
      by_cases h : a.1 < b.1
      · rw [ite_eq_left h]
        obtain ⟨hc,hs,hn⟩ := ih (b::ys) (List.pairwise_cons.mp hx).2 hy
        simp only [List.length_cons] at hc ⊢
        refine ⟨by omega,?_,?_⟩
        · intro z hz
          obtain ⟨k,h1,h2⟩ := hs z hz
          exact ⟨k,List.mem_cons_of_mem a h1,h2⟩
        · rintro he z ⟨k,h1,h2⟩
          rcases List.mem_cons.mp h1 with e|e
          · have hk : k = a.1 := congrArg Prod.fst e
            subst k
            exact discard h hy z.2 h2
          · exact hn he z ⟨k,e,h2⟩
      rw [ite_eq_right h]
      by_cases g : b.1 < a.1
      · rw [ite_eq_left g]
        obtain ⟨hc,hs,hn⟩ := inner (List.pairwise_cons.mp hy).2
        simp only [List.length_cons] at hc ⊢
        refine ⟨by omega,?_,?_⟩
        · intro z hz
          obtain ⟨k,h1,h2⟩ := hs z hz
          exact ⟨k,h1,List.mem_cons_of_mem b h2⟩
        · rintro he z ⟨k,h1,h2⟩
          rcases List.mem_cons.mp h2 with e|e
          · have hk : k = b.1 := congrArg Prod.fst e
            subst k
            exact discard g hx z.1 h1
          · exact hn he z ⟨k,h1,e⟩
      rw [ite_eq_right g]
      have eq := le_antisymm (le_of_not_gt g) (le_of_not_gt h)
      simp only [List.length_cons,Option.some.injEq]
      refine ⟨by omega,?_,by simp⟩
      rintro z rfl
      exact ⟨a.1, List.mem_cons_self,by rw [eq]; exact List.mem_cons_self⟩

/-- Sort the two lists and search the sorted copies. -/
def collide (xs ys : List (Record G)) : Option (Hit G) × ℕ :=
  let x := order xs
  let y := order ys
  let z := join x.1 y.1
  (z.1,x.2+y.2+z.2)

theorem collide_spec (xs ys : List (Record G)) :
    (∀ z, (collide xs ys).1 = some z → Matches xs ys z) ∧
    ((collide xs ys).1 = none ↔ ∀ z, ¬ Matches xs ys z) := by
  obtain ⟨_,hs,hn⟩ := join_spec _ _ (sorted xs) (sorted ys)
  simp only [Matches,order_mem] at hs hn
  refine ⟨hs, hn, ?_⟩
  intro he
  change (join (order xs).1 (order ys).1).1 = none
  cases h : (join (order xs).1 (order ys).1).1 with
  | none => rfl
  | some z => exact (he z (hs z h)).elim

/-- An explicit work bound in terms of a common table-size bound N. -/
theorem collide_cost {xs ys : List (Record G)} {N : ℕ}
    (hx : xs.length ≤ N) (hy : ys.length ≤ N) :
    (collide xs ys).2 ≤ (10 * Nat.log 2 N + 16) * N + 2 := by
  have hc := (join_spec _ _ (sorted xs) (sorted ys)).1
  rw [(order_spec xs).1,(order_spec ys).1,List.length_mergeSort,List.length_mergeSort] at hc
  have h (w : List (Record G)) (hw : w.length ≤ N) :
      (order w).2 ≤ (5*(Nat.log 2 N + 1)+1)*N+1 := by
    have hl := Nat.log_mono_right (b:=2) hw
    exact (order_spec w).2.trans (Nat.add_le_add_right (Nat.mul_le_mul (by omega) hw) _)
  have h1 := h xs hx
  have h2 := h ys hy
  simp only [collide]
  rw [(order_spec xs).1,(order_spec ys).1]
  rw [show 10 * Nat.log 2 N + 16 = 2 * (5*(Nat.log 2 N+1)+1)+4 by omega,
    Nat.add_mul,Nat.mul_assoc]
  omega

end QatlibQuantumCircuits.DepthOpt12.Ordered
