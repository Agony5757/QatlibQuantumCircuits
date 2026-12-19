module

public import QatlibQuantumCircuits.Papers.Hopps25.Reachability

/-!
# Space for the explicit parity table

The data counted here are binary coefficients, before storing angles
or the gate list. Distinct nonzero rows already suffice for the lower bound.
-/

@[expose] public section

namespace QatlibQuantumCircuits.Hopps25.Storage

open BinaryCircuit CnotHoles23

def cells (n t : ℕ) := n*n + t*n

theorem linear_terms (n t c : ℕ) (h : t ≤ c*n) : cells n t ≤ (c+1)*n^2 := by
  calc
    cells n t ≤ n*n+(c*n)*n := Nat.add_le_add_left (Nat.mul_le_mul_right n h) _
    _ = _ := by ring

noncomputable def rows (n : ℕ) : List (Bits (Fin n)) :=
  ((Finset.univ : Finset (Bits (Fin n))).erase 0).toList

theorem size (n : ℕ) : (rows n).length = 2^n-1 := by
  rw [rows,Finset.length_toList,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
  simp [Bits,F,ZMod.card]

theorem unique (n : ℕ) : (rows n).Nodup := Finset.nodup_toList _

theorem all_rows (n : ℕ) :
    ∃ w : Word (Fin n) (Bits (Fin n)), circuitParity (cnotList w) = 1 ∧
      (records w 1).Perm (table id (rows n)) := by
  have h : ∀ p ∈ table id (rows n), p.2 ≠ 0 := by
    intro p hp
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    exact (Finset.mem_erase.mp (Finset.mem_toList.mp hr)).1
  obtain ⟨gs,hg,_⟩ := routed_bound SimpleGraph.preconnected_top isUnit_one _ h
  obtain ⟨w,_,_,ha,hp⟩ := (accepts_iff ..).mp hg
  exact ⟨w,by simpa using ha,hp⟩

theorem growth (C N : ℕ) : ∃ n ≥ N, C*n^2 < cells n (rows n).length := by
  let k := 2*C + N + 2
  have hk : 2*C < k := by unfold k; omega
  have hk' : k+1 ≤ 2^k := Nat.lt_two_pow_self
  have hn : 0 < 2*k := by omega
  have hm : C*(2*k) < 2^(2*k) - 1 := by
    have hi : (k+1)*(k+1) ≤ 2^(2*k) := by
      rw [two_mul,pow_add]
      exact Nat.mul_le_mul hk' hk'
    have hs := Nat.mul_le_mul_right k hk.le
    rw [← mul_assoc C,mul_comm C 2]
    rw [Nat.add_mul,Nat.mul_add,one_mul,mul_one] at hi
    omega
  refine ⟨2*k,by unfold k; omega,?_⟩
  rw [size,cells,pow_two,← mul_assoc C]
  exact (Nat.mul_lt_mul_of_pos_right hm hn).trans_le (Nat.le_add_left _ _)

/-- Failure of a uniform quadratic coefficient bound on realizable inputs. -/
theorem no_quadratic :
    ¬ ∃ C N : ℕ, ∀ n ≥ N, ∀ w : Word (Fin n) (Bits (Fin n)),
      (records w 1).Perm (table id (rows n)) → cells n (records w 1).length ≤ C*n^2 := by
  rintro ⟨C,N,h⟩
  obtain ⟨n,hn,hg⟩ := growth C N
  obtain ⟨w,_,hw⟩ := all_rows n
  have he := h n hn w hw
  rw [hw.length_eq,table,List.length_map] at he
  exact hg.not_ge he

end QatlibQuantumCircuits.Hopps25.Storage
