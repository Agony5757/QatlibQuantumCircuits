module

public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Basic

/-!
# Costed sorting of half-word records

Comparison is on the product key. Equal keys keep their witnesses. The work
measure counts merge comparisons and explicitly charges the two half-list
traversals and length inspection at each internal node. Recursion stops at
singleton lists, irrespective of the fuel.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DepthOpt12.Ordered

variable {A : Type*}

/-- Merging compares heads until either list is empty. -/
def mergeTests (le : A → A → Bool) : List A → List A → ℕ
  | [], _ => 0
  | _::_, [] => 0
  | a::xs, b::ys => 1 + if le a b then mergeTests le xs (b::ys) else mergeTests le (a::xs) ys
termination_by xs ys => xs.length + ys.length

theorem merge_bound (le : A → A → Bool) (xs ys : List A) :
    mergeTests le xs ys ≤ xs.length + ys.length := by
  induction xs generalizing ys with
  | nil => simp [mergeTests]
  | cons a xs ih =>
    induction ys with
    | nil => simp [mergeTests]
    | cons b ys ih' =>
      have h := ih (b::ys)
      rw [mergeTests]
      simp only [List.length_cons] at h ih' ⊢
      split <;> omega

/-- The second component is the structural work for this particular sort. -/
def sortTree (le : A → A → Bool) : ℕ → List A → List A × ℕ
  | 0, xs => (xs,1)
  | k+1, xs =>
    if xs.length ≤ 1 then (xs,1) else
      let n := (xs.length+1)/2
      let l := sortTree le k (xs.take n)
      let r := sortTree le k (xs.drop n)
      (List.merge l.1 r.1 le, l.2+r.2 + 3*xs.length + mergeTests le l.1 r.1)

private theorem tiny (le : A → A → Bool) (xs : List A) (h : xs.length ≤ 1) :
    xs = xs.mergeSort le := by
  match xs with
  | [] => simp
  | [_] => simp
  | _::_::_ => simp at h

/-- The fuel is sufficient for the exact library merge sort and each level
incurs linear work in the input size. -/
theorem tree_spec (le : A → A → Bool) (k : ℕ) (xs : List A) (hk : xs.length ≤ 2^k) :
    (sortTree le k xs).1 = xs.mergeSort le ∧
      (sortTree le k xs).2 ≤ (5*k+1) * xs.length + 1 := by
  induction k generalizing xs with
  | zero =>
    rw [Nat.pow_zero] at hk
    exact ⟨tiny le xs hk,by simp [sortTree]⟩
  | succ k ih =>
    rw [sortTree]
    split
    next h => exact ⟨tiny le xs h, by simp⟩
    next hn =>
      rw [Nat.pow_succ] at hk
      let n := (xs.length+1)/2
      let l := xs.take n
      let r := xs.drop n
      have hl : l.length = n := by simp [l]; unfold n; omega
      have hr : r.length = xs.length-n := by simp [r]
      have hlr : l.length + r.length = xs.length := by unfold n at *; omega
      have hbound : l.length ≤ 2^k := by unfold n at *; omega
      have he : r.length ≤ l.length := by unfold n at *; omega
      have hg : l.length ≤ r.length + 1 := by unfold n at *; omega
      obtain ⟨el,cl⟩ := ih l hbound
      obtain ⟨er,cr⟩ := ih r (he.trans hbound)
      have eq := List.mergeSort_append (le:=le) l r he hg
      rw [show l++r=xs from List.take_append_drop _ _] at eq
      constructor
      · exact (congrArg₂ (fun a b => List.merge a b le) el er).trans eq.symm
      · have test := merge_bound le (sortTree le k l).1 (sortTree le k r).1
        rw [el,er,List.length_mergeSort,List.length_mergeSort,hlr] at test
        change (sortTree le k l).2 + (sortTree le k r).2 + 3 * xs.length +
          mergeTests le (sortTree le k l).1 (sortTree le k r).1 ≤ _
        have cost := Nat.add_le_add cl cr
        rw [show (5*k+1)*l.length+1+((5*k+1)*r.length+1) =
            (5*k+1)*(l.length+r.length)+2 by rw [Nat.mul_add];omega, hlr] at cost
        rw [show 5*(k+1)+1 = (5*k+1)+5 by omega,Nat.add_mul,el,er]
        omega

/-- An entry retains the two-sided key and the original half word. -/
abbrev Record (G : Type*) := G × List G

variable {G : Type*} [LinearOrder G]

def leKey (a b : Record G) : Bool := decide (a.1 ≤ b.1)

def order (xs : List (Record G)) := sortTree leKey (Nat.log 2 xs.length + 1) xs

theorem order_spec (xs : List (Record G)) :
    (order xs).1 = xs.mergeSort leKey ∧
      (order xs).2 ≤ (5 * (Nat.log 2 xs.length + 1)+1)*xs.length + 1 :=
  tree_spec _ _ _ (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le

theorem order_mem (xs : List (Record G)) (x : Record G) :
    x ∈ (order xs).1 ↔ x ∈ xs := by rw [(order_spec xs).1,List.mem_mergeSort]

theorem sorted (xs : List (Record G)) :
    (order xs).1.Pairwise (fun a b => a.1 ≤ b.1) := by
  rw [(order_spec xs).1]
  have ht : ∀ a b c : Record G, leKey a b → leKey b c → leKey a c := by
    simp only [leKey,decide_eq_true_eq]
    exact fun _ _ _ => le_trans
  have htot : ∀ a b : Record G, leKey a b || leKey b a := by
    intro a b
    simp only [Bool.or_eq_true,leKey,decide_eq_true_eq]
    exact le_total _ _
  exact (List.pairwise_mergeSort ht htot xs).imp (fun h => of_decide_eq_true h)

end QatlibQuantumCircuits.DepthOpt12.Ordered
