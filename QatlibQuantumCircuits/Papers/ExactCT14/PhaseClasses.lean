module

public import QatlibQuantumCircuits.Papers.ExactCT14.ResidueArithmetic

/-!
# The four phase classes modulo δ³

The exponent is reduced modulo four only after passing to the residue ring.
The physical phases still have period eight. These are the phase tests in
Russell's Lemmas 6 and 7.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.ExactCT14

/-- A representative exponent specifying the two higher digits of an odd residue. -/
def expBits (b c : F) : ℕ := b.val + 2 * c.val

theorem expBits_lt : ∀ b c : F, expBits b c < 4 := by decide

/-- Every odd residue is a T phase. -/
theorem res_expBits (b c : F) : res (ζ ^ expBits b c) = ⟨1,b,c⟩ := by
  rcases cases_bit b with rfl|rfl <;> rcases cases_bit c with rfl|rfl
  · exact (show res (ζ^0) = _ by rw [pow_zero, res_one])
  · change res (ζ^2) = _
    rw [pow_two, res_mul phase_mem phase_mem, res_phase]
    rfl
  · change res (ζ^1) = _
    rw [pow_one, res_phase]
  · change res (ζ^3) = _
    rw [show ζ^3 = ζ*ζ*ζ by ring, res_mul (cyclo.mul_mem phase_mem phase_mem) phase_mem,
      res_mul phase_mem phase_mem, res_phase]
    rfl

theorem res_pow_mod (n : ℕ) : res (ζ^n) = res (ζ^(n%4)) := by
  rw [CliffordZx18.omega_pow_reduce n]
  have aux (m : ℕ) : res ((-1 : ℂ)^m) = res 1 := by
    induction m with
    | zero => rw [pow_zero]
    | succ m ih =>
      rw [pow_succ, mul_neg_one, res_neg (cyclo.pow_mem (cyclo.neg_mem cyclo.one_mem) _), ih]
  rw [res_mul (cyclo.pow_mem (cyclo.neg_mem cyclo.one_mem) _)
    (cyclo.pow_mem phase_mem _), aux, res_one]
  simp [Digits.mul, ζ]

private theorem phase_table (n : ℕ) : res (ζ^n) =
    ⟨1,↑(n%4%2),↑(n%4/2)⟩ := by
  rw [res_pow_mod]
  have h : n%4 = 0 ∨ n%4 = 1 ∨ n%4 = 2 ∨ n%4 = 3 := by omega
  rcases h with he|he|he|he <;> rw [he]
  · exact res_expBits 0 0
  · exact res_expBits 1 0
  · exact res_expBits 0 1
  · exact res_expBits 1 1

/-- Equality of the two higher digits detects the exponent residue. -/
theorem phase_congruent (m n : ℕ) : Cong 3 (ζ^m) (ζ^n) ↔ m % 4 = n % 4 := by
  rw [← res_eq (cyclo.pow_mem phase_mem _) (cyclo.pow_mem phase_mem _)]
  constructor
  · intro h
    rw [phase_table, phase_table] at h
    have h' : ∀ i j : Fin 4, (Digits.mk 1 (↑(i.val%2)) (↑(i.val/2))) =
        ⟨1,↑(j.val%2),↑(j.val/2)⟩ → i.val = j.val := by decide
    exact h' ⟨m%4,by omega⟩ ⟨n%4,by omega⟩ h
  · intro h
    rw [res_pow_mod m, res_pow_mod n, h]

/-- Lemma 6, including the converse. -/
theorem phase_pair (m n : ℕ) : Cong 3 (ζ^m + ζ^n) 0 ↔ m % 4 = n % 4 := by
  rw [← phase_congruent]
  have h := plus_minus (show 3 ≤ 4 by decide) (ζ^m) (cyclo.pow_mem phase_mem n)
  constructor
  · intro g
    simpa only [Cong, sub_zero] using h.symm.trans g
  · intro g
    apply h.trans
    simpa only [Cong, sub_zero] using g

/-- All equal, two equal pairs, or pairwise distinct, in the displayed order. -/
def FourPattern (a b c d : ℕ) : Prop :=
  (a=b ∧ b=c ∧ c=d) ∨ (a=b ∧ c=d ∧ a≠c) ∨
    (a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d)

set_option synthInstance.maxSize 2048 in
/-- Lemma 7. Three placements of the partner of the first entry suffice. -/
theorem phase_four_pattern (w x y z : ℕ)
    (h : Cong 3 (ζ^w + ζ^x + ζ^y + ζ^z) 0) :
    FourPattern (w%4) (x%4) (y%4) (z%4) ∨ FourPattern (w%4) (y%4) (x%4) (z%4) ∨
    FourPattern (w%4) (z%4) (x%4) (y%4) := by
  have hw := cyclo.pow_mem phase_mem w
  have hx := cyclo.pow_mem phase_mem x
  have hy := cyclo.pow_mem phase_mem y
  have hz := cyclo.pow_mem phase_mem z
  rw [← res_eq (cyclo.add_mem (cyclo.add_mem (cyclo.add_mem hw hx) hy) hz) cyclo.zero_mem,
    res_add (cyclo.add_mem (cyclo.add_mem hw hx) hy) hz,
    res_add (cyclo.add_mem hw hx) hy, res_add hw hx,
    phase_table, phase_table, phase_table, phase_table, res_zero] at h
  let tab (n : Fin 4) := Digits.mk 1 (↑(n.val%2)) (↑(n.val/2))
  have aux : ∀ a b c d : Fin 4,
      (((tab a).add (tab b)).add (tab c)).add (tab d) = ⟨0,0,0⟩ →
      FourPattern a b c d ∨ FourPattern a c b d ∨ FourPattern a d b c := by
    unfold FourPattern tab
    decide
  exact aux ⟨w%4,by omega⟩ ⟨x%4,by omega⟩ ⟨y%4,by omega⟩ ⟨z%4,by omega⟩ h

end QatlibQuantumCircuits.ExactCT14
