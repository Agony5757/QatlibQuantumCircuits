module

public import QatlibQuantumCircuits.Papers.CnotHoles23.PortSum

/-!
# Exact contraction of a cut circuit

The complete open permutation, with its input and output labels fixed,
determines the result of every simultaneous substitution. No per-slice
hypothesis is needed. The proof sums over the earlier output of each hole.
-/

@[expose] public section
noncomputable section

namespace QatlibQuantumCircuits.CnotHoles23

variable {V H : Type*} [DecidableEq V] [DecidableEq H] [Fintype H]

def summand (p : H → Local) (w : Word V H) (ψ : Amplitudes V)
    (y : Bits V) (b : Bits H) : ℂ :=
  let z := back w (y,b)
  weights p (names w) z.2 b * ψ z.1

def contract (p : H → Local) (w : Word V H) (ψ : Amplitudes V) (y : Bits V) :=
  ∑ b : Bits H, summand p w ψ y b

theorem contract_nil (p : H → Local) (ψ : Amplitudes V) :
    contract p [] ψ = ψ := by
  funext y
  rw [contract,Finset.sum_eq_single 0]
  · change weights p [] 0 0 * ψ y = _
    rw [weight_empty,one_mul]
  · intro b _ hb
    obtain ⟨h,he⟩ := Function.ne_iff.mp hb
    rw [summand]
    rw [weight_missing _ _ _ _ (h:=h) (by simp [names,cuts]) he,zero_mul]
  · simp

theorem contract_cx (p : H → Local) (w : Word V H) (ψ : Amplitudes V) (g : BinaryCircuit.Cnot V) :
    contract p (w++[.cx g]) ψ = step p (contract p w ψ) (.cx g) := by
  funext y
  change _ = contract p w ψ (toggle g y)
  simp [contract,summand,names,cuts,back_append,move]

theorem insert_summand (p : H → Local) (w : Word V H) (ψ : Amplitudes V)
    (i : V) {h : H} (hh : h ∉ names w) (y : Bits V) (b : Bits H) :
    summand p (w ++ [.hole i h]) ψ y b =
    p h (y i) (b h) * summand p w ψ (Function.update y i (b h)) (Function.update b h 0) := by
  have he : names ([.hole i h] : Word V H) = [h] := rfl
  simp only [summand,names_append,he,back_append,back_cons,back_nil,move,exchange]
  rw [back_fresh _ _ _ hh,back_fresh _ _ _ hh,weight_insert _ _ _ _ hh,mul_assoc]
  congr 2
  unfold weights
  apply Finset.prod_congr rfl
  intro k _
  by_cases hk : k=h
  · simp [hk,hh]
  · simp [hk]

theorem contract_hole (p : H → Local) (w : Word V H) (ψ : Amplitudes V)
    (i : V) {h : H} (hh : h ∉ names w) :
    contract p (w ++ [.hole i h]) ψ = step p (contract p w ψ) (.hole i h) := by
  funext y
  simp only [contract,insert_summand _ _ _ _ hh,step,localAction,Finset.mul_sum]
  apply split_sum h (fun c b => p h (y i) c * summand p w ψ (Function.update y i c) b)
  intro c b hb
  simp only [summand,weight_missing _ _ _ _ hh hb,zero_mul,mul_zero]

/-- The open action and its port weights compute the chronological circuit. -/
theorem contraction (p : H → Local) (w : Word V H) (hw : Once w) (ψ : Amplitudes V) :
    contract p w ψ = play p w ψ := by
  induction w using List.reverseRecOn with
  | nil => exact contract_nil _ _
  | append_singleton w a ih =>
    have he := List.nodup_append.mp (show (names w ++ names [a]).Nodup by
      rw [← names_append];exact hw)
    rw [play_append]
    cases a with
    | cx g => rw [contract_cx,ih he.1];rfl
    | hole i h =>
      have fresh : h ∉ names w := fun hm => he.2.2 h hm h (show h ∈ names [.hole i h] by
        simp [names,cuts]) rfl
      rw [contract_hole _ _ _ _ fresh,ih he.1]
      rfl

/-- A global replacement may change every individual interval. -/
theorem replace_open {u v : Word V H} (hu : Once u) (hv : Once v)
    (hn : ∀ h, h ∈ names u ↔ h ∈ names v) (hp : back u = back v) (p : H → Local) :
    play p u = play p v := by
  funext ψ
  rw [← contraction p _ hu,← contraction p _ hv]
  funext y
  simp only [contract,summand,weights,hp,hn]

end QatlibQuantumCircuits.CnotHoles23
