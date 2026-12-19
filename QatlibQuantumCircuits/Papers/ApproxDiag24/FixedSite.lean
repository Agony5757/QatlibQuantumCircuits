module

public import QatlibQuantumCircuits.Papers.ApproxDiag24.Site
public import QatlibQuantumCircuits.Papers.CnotHoles23.Reduction

/-!
# All rotations at one physical site

The CNOTs in each compute and uncompute network may use other targets.
-/

@[expose] public section

namespace QatlibQuantumCircuits.ApproxDiag24

open BinaryCircuit CnotHoles23 Matrix
open Hopps25 (records table)

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem records_block {H : Type*} (gs : List (Cnot V)) (A : Mat V) :
    records (block (H := H) gs) A = [] := by
  induction gs generalizing A with
  | nil => rfl
  | cons g gs ih => exact ih _

def gadget (t : V) (s : Mask V) (gs : List (Cnot V)) : Word V (Mask V) :=
  block gs ++ [.hole t s] ++ block gs.reverse

theorem compute (t : V) (s : Mask V) {gs : List (Cnot V)} (h : circuitParity gs t = s) :
    records (gadget t s gs) 1 = [(s,s)] ∧
    circuitParity (cnotList (gadget t s gs)) = 1 ∧
    cuts (gadget t s gs) = [(t,s)] ∧ (cnotList (gadget t s gs)).length = 2 * gs.length := by
  have he : cnotList ([Event.hole t s] : Word V (Mask V)) = [] := rfl
  have hc : cuts ([Event.hole t s] : Word V (Mask V)) = [(t,s)] := rfl
  simp only [gadget,Hopps25.record_append,records_block,cnotList_append,cuts_append,
    cnotList_block,cuts_block,he,hc]
  simp [h,records,circuitParity_append,circuitParity_rev_mul,two_mul]

theorem same_site (t : V) (rs : List (Mask V)) (h : ∀ s ∈ rs, s ≠ 0) :
    ∃ w, records w 1 = table id rs ∧ circuitParity (cnotList w) = 1 ∧
      cuts w = rs.map (Prod.mk t) ∧ (cnotList w).length ≤ rs.length * (2*(Fintype.card V+1)) := by
  induction rs with
  | nil => exact ⟨[],rfl,rfl,rfl,by simp [cnotList]⟩
  | cons s rs ih =>
    obtain ⟨w,ha,hb,hc,hd⟩ := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    obtain ⟨gs,hg,hl⟩ := any_site t (h s List.mem_cons_self)
    obtain ⟨he,hf,hi,hj⟩ := compute t s hg
    refine ⟨gadget t s gs ++ w,?_,?_,?_,?_⟩
    · rw [Hopps25.record_append,he,hf,one_mul,ha]
      rfl
    · rw [cnotList_append,circuitParity_append,hb,hf,one_mul]
    · rw [cuts_append,hi,hc]
      rfl
    · rw [cnotList_append,List.length_append,hj,List.length_cons,Nat.succ_mul rs.length,add_comm]
      exact Nat.add_le_add hd (Nat.mul_le_mul_left _ hl)

theorem fixed_site {n : ℕ} (t : Fin n) (S : Finset (Mask (Fin n))) :
    ∃ w : Template n, Built S w ∧ cuts w = (S.erase 0).toList.map (Prod.mk t) ∧
      (cnotList w).length ≤ (S.erase 0).card * (2*(n+1)) := by
  obtain ⟨w,he,hf,hc,hl⟩ := same_site t (S.erase 0).toList
    (fun _ h => (Finset.mem_erase.mp (Finset.mem_toList.mp h)).1)
  have hr : (job S).Realizes w :=
    ⟨fun g _ => g.distinct,by simp [job,hf],List.Perm.of_eq he⟩
  exact ⟨w,⟨hr,fun a => ⟨(circuit_cost hr a).1,(circuit_cost hr a).2.1,
    (circuit_cost hr a).2.2,execute hr a⟩⟩,hc,by simpa using hl⟩

end QatlibQuantumCircuits.ApproxDiag24
