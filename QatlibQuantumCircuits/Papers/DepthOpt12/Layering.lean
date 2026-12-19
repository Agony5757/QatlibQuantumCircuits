module

public import QatlibQuantumCircuits.Papers.DepthOpt12.BoundedSearch
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-!
# Critical paths and legal simultaneous layers

A path follows gates in their original order, moving along a wire shared by
each successive pair. A skip over an intermediate use of that wire can only
shorten a path. Peeling the gates with no earlier dependency gives one legal
layer, and every nonempty path in the remainder extends backwards by a gate.
-/

@[expose] public section

namespace QatlibQuantumCircuits.DepthOpt12

/-- Wire-local instructions. Gates on disjoint sets commute in the given semantics. -/
structure Device (A W G : Type*) [Group G] where
  wires : A → Finset W
  gate : A → G
  active : ∀ a, (wires a).Nonempty
  independent : ∀ a b, Disjoint (wires a) (wires b) → Commute (gate a) (gate b)

namespace Device

variable {A W G : Type*} [Group G] (D : Device A W G)

def free (a b : A) : Prop := Disjoint (D.wires a) (D.wires b)

/-- One nonempty layer of pairwise disjoint instructions. -/
def Layer (u : List A) : Prop := u ≠ [] ∧ u.Pairwise D.free

/-- The critical-path bound on the given circuit, including the empty circuit. -/
def Depth (w : List A) (d : ℕ) : Prop :=
  ∀ p : List A, p.Sublist w → p.IsChain (fun a b => ¬ D.free a b) → p.length ≤ d

def value (w : List A) := (w.map D.gate).prod

@[simp] theorem value_nil : D.value [] = 1 := rfl
@[simp] theorem value_cons (a : A) (w : List A) : D.value (a::w) = D.gate a * D.value w := rfl

@[simp] theorem value_append (u v : List A) :
    D.value (u ++ v) = D.value u * D.value v := by simp [value]

/-- A path visits at most one instruction of a disjoint layer. -/
theorem layer_depth {u : List A} (h : u.Pairwise D.free) : D.Depth u 1 := by
  intro p hp hc
  have hu := h.sublist hp
  match p with
  | [] => simp
  | [_] => simp
  | a::b::p =>
    exact ((List.isChain_cons_cons.mp hc).1 ((List.pairwise_cons.mp hu).1 b
      List.mem_cons_self)).elim

theorem depth_append {u v : List A} {d e : ℕ} (hu : D.Depth u d) (hv : D.Depth v e) :
    D.Depth (u++v) (d+e) := by
  intro p hp hc
  obtain ⟨l,r,rfl,hl,hr⟩ := List.sublist_append_iff.mp hp
  rw [List.length_append]
  exact Nat.add_le_add (hu _ hl (hc.prefix (List.prefix_append _ _)))
    (hv _ hr (hc.suffix (List.suffix_append _ _)))

theorem depth_nil : D.Depth [] 0 := by
  intro p hp _
  simpa using hp.length_le

/-- Front layer and residual word, with the path-lifting invariant needed
when the prefix already scanned contains blocked gates. -/
private structure Split (seen w u v : List A) : Prop where
  perm : w.Perm (u++v)
  residual : v.Sublist w
  product : D.value w = D.value u * D.value v
  pairwise : u.Pairwise D.free
  avoids : ∀ a ∈ u, ∀ b ∈ seen, D.free b a
  extendsPath : ∀ a p, (a::p).Sublist v →
    (∃ b ∈ seen, ¬ D.free b a) ∨ (∃ b, ¬ D.free b a ∧ (b::a::p).Sublist w)

/-- Greedy scheduling places every gate with no preceding conflict in front. -/
private theorem split_exists (w seen : List A) : ∃ u v, D.Split seen w u v := by
  induction w generalizing seen with
  | nil =>
    exact ⟨[],[],by constructor <;> simp⟩
  | cons a w ih =>
    obtain ⟨u,v,s⟩ := ih (a::seen)
    have hu (x : A) (hx : x ∈ u) := s.avoids x hx a List.mem_cons_self
    have hs (x : A) (hx : x ∈ u) (b : A) (hb : b ∈ seen) :=
      s.avoids x hx b (List.mem_cons_of_mem _ hb)
    have lift (x : A) (p : List A) (hp : (x::p).Sublist v) :
        (∃ b ∈ seen, ¬ D.free b x) ∨ (∃ b, ¬ D.free b x ∧ (b::x::p).Sublist (a::w)) := by
      obtain ⟨b,hb,h⟩|⟨b,hb,h⟩ := s.extendsPath x p hp
      · rcases List.mem_cons.mp hb with rfl | hb
        · exact .inr ⟨_,h,(hp.trans s.residual).cons_cons _⟩
        · exact .inl ⟨b,hb,h⟩
      · exact .inr ⟨b,hb,h.cons _⟩
    by_cases ok : ∀ b ∈ seen, D.free b a
    · refine ⟨a::u,v,s.perm.cons a,s.residual.cons a,?_,List.pairwise_cons.mpr ⟨hu,s.pairwise⟩,
        ?_,lift⟩
      · rw [value_cons,value_cons,s.product,mul_assoc]
      · intro x hx
        exact (List.mem_cons.mp hx).elim (fun he => he.symm ▸ ok) (hs x)
    · push Not at ok
      have hm : Commute (D.gate a) (D.value u) := by
        apply Commute.list_prod_right
        intro b hb
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
        exact D.independent a x (hu x hx)
      refine ⟨u,a::v,(s.perm.cons a).trans List.perm_middle.symm,s.residual.cons_cons a,
        ?_,s.pairwise,hs,?_⟩
      · rw [value_cons,value_cons,s.product,← mul_assoc,hm.eq,mul_assoc]
      · intro x p hxp
        rcases List.sublist_cons_iff.mp hxp with h|⟨q,e,hq⟩
        · exact lift _ _ h
        · cases e
          exact .inl ok

/-- Removing a full front of the dependency graph saves at least one unit
of critical-path length, without changing the product. -/
theorem peel {w : List A} {d : ℕ} (h : D.Depth w (d+1)) :
    ∃ u v, w.Perm (u++v) ∧ D.value w = D.value u * D.value v ∧
      u.Pairwise D.free ∧ D.Depth v d := by
  obtain ⟨u,v,s⟩ := D.split_exists w []
  refine ⟨u,v,s.perm,s.product,s.pairwise,?_⟩
  intro p hp hc
  cases p with
  | nil => exact Nat.zero_le _
  | cons a p =>
    obtain ⟨_,hne,_⟩ | ⟨b,hb,hp'⟩ := s.extendsPath a p hp
    · contradiction
    exact Nat.le_of_succ_le_succ (h _ hp' (List.isChain_cons_cons.mpr ⟨hb,hc⟩))

/-- Every depth-bounded circuit has a product-preserving legal layering of
at most that many stages, retaining all original occurrences. -/
theorem schedule {w : List A} {d : ℕ} (h : D.Depth w d) :
    ∃ ls : List (List A), ls.length ≤ d ∧ (∀ u ∈ ls, D.Layer u) ∧
      w.Perm ls.flatten ∧ D.value w = D.value ls.flatten := by
  induction d generalizing w with
  | zero =>
    cases w with
    | nil => exact ⟨[],by simp⟩
    | cons a w =>
      have := h [a] ((List.nil_sublist w).cons_cons a) (by simp)
      simp at this
  | succ d ih =>
    obtain ⟨u,v,hp,he,hu,hv⟩ := D.peel h
    obtain ⟨ls,hl,hg,hm,hf⟩ := ih hv
    by_cases h0 : u=[]
    · subst u
      simp only [List.nil_append] at hp
      simp only [value_nil,one_mul] at he
      exact ⟨ls,by omega,hg,hp.trans hm,he.trans hf⟩
    · refine ⟨u::ls,by simp [hl],?_,?_,?_⟩
      · intro l hl'
        rcases List.mem_cons.mp hl' with rfl | h'
        · exact ⟨h0,hu⟩
        · exact hg _ h'
      · rw [List.flatten_cons]
        exact hp.trans (hm.append_left _)
      · rw [List.flatten_cons,value_append,he,hf]

end Device

end QatlibQuantumCircuits.DepthOpt12
