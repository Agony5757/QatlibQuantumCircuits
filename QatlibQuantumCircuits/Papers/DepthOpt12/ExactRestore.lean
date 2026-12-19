module

public import QatlibQuantumCircuits.Papers.DepthOpt12.PhaseRange
public import QatlibQuantumCircuits.Papers.DepthOpt12.ReverseLayers

/-!
# Exact recovery from a projective implementation

The product of the given word and the inverse of an exact witness has
constant diagonal z. Thus the phase belongs to the coefficient ring even
when the target itself has no entry equal to one.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.DepthOpt12.Hardware

open ExactCT14 Matrix
open scoped ComplexConjugate

variable {W : Type} [Fintype W] [DecidableEq W]

theorem relative_phase {u v : List (Instr W)} {z : ℂ} (hz : conj z * z = 1)
    (h : (value v).val = z • (value u).val) : ∃ k : ℕ, k < 8 ∧ z = ζ^k := by
  let x : Register W := fun _ => false
  have e : (value u).val * ((value u)⁻¹).val = 1 :=
    congrArg Subtype.val (mul_inv_cancel (value u))
  apply global_phase (w:=v++dagger u) (x:=x) (y:=x) hz
  rw [product_append,dagger_value]
  change ((value v).val * ((value u)⁻¹).val) x x = _
  rw [h,Matrix.smul_mul,e,Matrix.smul_apply,smul_eq_mul,one_apply_eq,mul_one]

/-- At most 42 additional letters suffice, all of them Clifford.
The witness u is used only to establish exact realizability. -/
theorem exact_restore (i : W) {u v : List (Instr W)}
    (h : PhaseEquivalent (value u).val (value v).val) :
    ∃ p : List (Instr W), FreeWord p ∧ p.length ≤ 42 ∧
      value (p++v) = value u ∧ (bill (p++v)).t = (bill v).t := by
  obtain ⟨z,hz,he⟩ := h
  obtain ⟨k,hk,rfl⟩ := relative_phase hz he
  let p := (List.replicate k (correction i)).flatten
  obtain ⟨hl,hp⟩ := restore i k (value u).val
  have hf : FreeWord p := by
    intro g hg
    obtain ⟨l,h,hm⟩ := List.mem_flatten.mp hg
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp h
    obtain ⟨m,h',hm'⟩ := List.mem_flatten.mp hm
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp h'
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm'
    rcases hm' with rfl|rfl <;> rfl
  refine ⟨p,hf,hl.le.trans (by omega),?_,?_⟩
  · apply Subtype.ext
    rw [product_append]
    change (value p).val * (value v).val = _
    rw [he]
    exact hp
  · have e (q : List (Instr W)) (hq : FreeWord q) : (bill q).t = 0 := by
      induction q with
      | nil => rfl
      | cons g q ih =>
        have h := hq g List.mem_cons_self
        have hq' := ih (fun a ha => hq a (List.mem_cons_of_mem _ ha))
        obtain ⟨j,g⟩ := g
        cases g <;> simp [bill,Bill.plus,price,paid,hq'] at h ⊢
    rw [bill_append,Bill.plus,e p hf,Nat.zero_add]

end QatlibQuantumCircuits.DepthOpt12.Hardware
