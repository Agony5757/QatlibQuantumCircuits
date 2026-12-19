module

public import QatlibQuantumCircuits.Papers.DepthOpt12.Rounds

/-!
# Clean schedules from partitions

Partitions keep occurrences rather than sets of distinct row values. The
rank criterion applies to each parallel round. The final binary map is
implemented once after all the phase rounds.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.DepthOpt12.Phase

open Matrix BinaryCircuit

/-- The CNOT-only tail incurs no further T-depth. -/
structure Schedule (W : Type*) where
  rounds : List (Round W)
  output : List (Cnot W)

variable {V W : Type*}

def Schedule.word (p : Schedule W) := flatten p.rounds ++ network p.output

/-- A certified upper bound on T-depth. Each round has pairwise distinct
T sites and all its other operations are CNOTs. -/
def Schedule.depth (p : Schedule W) := p.rounds.length

/-- Integer ceiling of k divided by m+1. -/
def stages (k m : ℕ) := (k+m)/(m+1)

theorem stages_iff (k m d : ℕ) : stages k m ≤ d ↔ k ≤ (m+1)*d := by
  rw [stages,← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul (by omega),Nat.succ_mul, Nat.mul_comm d]
  omega

private theorem split_into {α : Type*} (l : List α) (m d : ℕ) (h : l.length ≤ (m+1)*d) :
    ∃ bs : List (List α), bs.flatten = l ∧ bs.length ≤ d ∧ ∀ b ∈ bs, b.length ≤ m+1 := by
  induction d generalizing l with
  | zero =>
    have h0 : l = [] := by simpa using h
    subst l
    exact ⟨[],by simp⟩
  | succ d ih =>
    rw [Nat.mul_succ] at h
    obtain ⟨bs,he,hl,hb⟩ := ih (l.drop (m+1)) (by rw [List.length_drop]; omega)
    refine ⟨l.take (m+1)::bs,?_,by simp [hl],?_⟩
    · rw [List.flatten_cons,he,List.take_append_drop]
    · intro b hmem
      rcases List.mem_cons.mp hmem with rfl|hm
      · rw [List.length_take]; omega
      · exact hb _ hm

variable [Fintype V] [Fintype W]

/-- Occurrences may be reordered, but neither repeated terms nor zero terms
may silently disappear. -/
def Partition (W : Type*) [Fintype W] (fs : List (Bits V)) (bs : List (List (Bits V))) : Prop :=
  bs.flatten.Perm fs ∧ ∀ b ∈ bs, Fits W b

/-- A universally feasible partition for the nonzero terms extracted from a word. -/
theorem uniform_partition {fs : List (Bits V)} {m : ℕ}
    (hc : Fintype.card W = Fintype.card V + m) (hn : ∀ f ∈ fs, f ≠ 0) :
    ∃ bs, Partition W fs bs ∧ bs.length ≤ stages fs.length m := by
  obtain ⟨bs,he,hl,hb⟩ := split_into fs m (stages fs.length m) ((stages_iff _ _ _).mp le_rfl)
  refine ⟨bs,⟨by rw [he],fun b hm => fits_succ hc ?_ (hb b hm)⟩,hl⟩
  intro f hf
  apply hn f
  rw [← he]
  exact List.mem_flatten.mpr ⟨b,hm,hf⟩

/-- A least feasible partition exists, possibly using fewer stages than the
uniform ceiling. This compares partitions of the fixed phase list. -/
theorem least_partition {fs : List (Bits V)} {m : ℕ}
    (hc : Fintype.card W = Fintype.card V + m) (hn : ∀ f ∈ fs, f ≠ 0) :
    ∃ bs, Partition W fs bs ∧ bs.length ≤ stages fs.length m ∧
      ∀ cs, Partition W fs cs → bs.length ≤ cs.length := by
  classical
  obtain ⟨bs,hb,le⟩ := uniform_partition hc hn
  have ex : ∃ d, ∃ cs, Partition W fs cs ∧ cs.length = d := ⟨_,bs,hb,rfl⟩
  obtain ⟨cs,hc',he⟩ := Nat.find_spec ex
  exact ⟨cs,hc',he.le.trans ((Nat.find_min' ex ⟨_,hb,rfl⟩).trans le),
    fun ds hd => he.le.trans (Nat.find_min' ex ⟨ds,hd,rfl⟩)⟩

variable [DecidableEq W]

/-- Realize any feasible partition, including a least one, on the same clean
input embedding. The certificate bounds the very same word's T-depth and count. -/
theorem schedule_partition (a : Bits V →ₗ[Bit] Bits W) (ha : Function.Injective a)
    {fs : List (Bits V)} {bs : List (List (Bits V))} (h : Partition W fs bs)
    {M : Matrix V V Bit} [DecidableEq V] (inv : IsUnit M) :
    ∃ p : Schedule W, p.depth = bs.length ∧ tcount p.word = fs.length ∧
      ∀ x, act p.word (a x) = (a (M *ᵥ x),exponent fs x) := by
  obtain ⟨rs,hl,ht,hg⟩ := batches a ha bs h.2
  have hi : Function.Injective (a.comp M.mulVecLin) :=
    ha.comp (mulVec_injective_iff_isUnit.mpr inv)
  obtain ⟨L,hL⟩ := extend_embedding ha hi
  obtain ⟨w,hw⟩ := cnot_word L
  refine ⟨⟨rs,w⟩,hl,?_,?_⟩
  · simp only [Schedule.word,tcount_append,ht,tcount_network,Nat.add_zero,h.1.length_eq]
  · intro x
    simp only [Schedule.word,act_append,hg,act_network,hw,hL,Nat.add_zero,exponent_perm h.1]
    rfl

variable [DecidableEq V]

/-- Reconstitute an arbitrary reversible output with exactly the prescribed
nonzero forms and the stated ancillary T-depth bound. -/
theorem schedule_forms (a : Bits V →ₗ[Bit] Bits W) (ha : Function.Injective a)
    {m : ℕ} (hc : Fintype.card W = Fintype.card V + m)
    (fs : List (Bits V)) (hn : ∀ f ∈ fs, f ≠ 0) {M : Matrix V V Bit} (inv : IsUnit M) :
    ∃ p : Schedule W, p.depth ≤ stages fs.length m ∧ tcount p.word = fs.length ∧
      ∀ x, act p.word (a x) = (a (M *ᵥ x),exponent fs x) := by
  obtain ⟨bs,hb,le⟩ := uniform_partition hc hn
  obtain ⟨p,he,ht,hg⟩ := schedule_partition a ha hb inv
  exact ⟨p,he.le.trans le,ht,hg⟩

end QatlibQuantumCircuits.DepthOpt12.Phase
