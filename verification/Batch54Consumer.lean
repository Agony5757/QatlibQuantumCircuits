module

import QatlibQuantumCircuits.Papers.AdaptiveTree24.PauliSupport
import QatlibQuantumCircuits.Papers.CommuteMap19.SharedCnot
import QatlibQuantumCircuits.Papers.Duostra24.OccupiedPath
import QatlibQuantumCircuits.Papers.Muqut19.ActivationConstraints
import QatlibQuantumCircuits.Papers.Placement08.CouplingTime
import QatlibQuantumCircuits.Papers.Subarch23.EmbeddedRoutes
import QatlibQuantumCircuits.Papers.TernaryMap20.CompleteTreeCount
import QatlibQuantumCircuits.Papers.VariAware21.ErrorProduct

open QatlibQuantumCircuits

example {Q : Type} (w : Finset Q) (u v : Q → Bool × Bool) :
    AdaptiveTree24.weight w (fun q => AdaptiveTree24.multiplyLabel (u q) (v q)) =
      (w.filter fun q => u q ≠ v q).card :=
  AdaptiveTree24.product_weight w u v

example (a b c : Bool) :
    let p := CommuteMap19.firstThird a b c
    let q := CommuteMap19.secondThird a b c
    CommuteMap19.secondThird p.1 p.2.1 p.2.2 = CommuteMap19.firstThird q.1 q.2.1 q.2.2 :=
  CommuteMap19.shared_target a b c

example (t s : ℕ) (waits : List ℕ) (hw : ∀ x ∈ waits, x ≤ s) :
    Duostra24.arrival t waits s = s + waits.length * t :=
  Duostra24.arrival_unblocked t waits s hw

example (active blocked : Bool) (h : active.toNat + blocked.toNat ≤ 1) (hb : blocked = true) :
    active = false :=
  Muqut19.blocked_not_active active blocked h hb

example {P : Type} (w : P → P → ℝ) (gates : List (P × P × ℝ)) (k : ℝ) :
    Placement08.serializedTime w (gates.map fun (a, b, t) => (a, b, k * t)) =
      k * Placement08.serializedTime w gates :=
  Placement08.duration_rescale w gates k

example {A B : Type} {s : SimpleGraph A} {g : SimpleGraph B}
    (e : s ↪g g) {a b : A} (route : s.Walk a b) :
    g.dist (e a) (e b) ≤ route.length :=
  Subarch23.containing_distance_le e route

example (height : ℕ) : TernaryMap20.internalNodes height = (3 ^ height - 1) / 2 :=
  TernaryMap20.internal_nodes_closed height

example (errors : List ℝ) (m : ℝ) (hm : m ≤ 1) (h : ∀ e ∈ errors, e ≤ m) :
    (1 - m) ^ errors.length ≤ (errors.map fun e => 1 - e).prod :=
  VariAware21.fidelity_floor errors m hm h
