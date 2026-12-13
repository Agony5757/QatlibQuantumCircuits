module

import QatlibQuantumCircuits.Papers.Canopus26.WireCost
import QatlibQuantumCircuits.Papers.CubeSwitch07.AntipodalTransfer
import QatlibQuantumCircuits.Papers.HeavyRouting23.RelayGate
import QatlibQuantumCircuits.Papers.LatticeDepth13.LightconeBox
import QatlibQuantumCircuits.Papers.LinearSynth11.LineCost
import QatlibQuantumCircuits.Papers.Mlqm24.RelabelBlock
import QatlibQuantumCircuits.Papers.RoutingRl19.BellmanUpdate
import QatlibQuantumCircuits.Papers.SwapLightcone24.LaplacianLabels

open QatlibQuantumCircuits

example (a b cost t : ℝ) (ha : a ≤ t) (hb : b ≤ t) :
    Canopus26.completion a b cost ≤ t + cost :=
  Canopus26.earliest_completion a b cost t ha hb

example (n : ℕ) (src : Fin n → Bool) :
    CubeSwitch07.transfer n src (fun i => !src i) = (-Complex.I) ^ n :=
  CubeSwitch07.antipodal_amplitude n src

example {A : Type} (g : A × A → A × A) (l m r : A) :
    HeavyRouting23.relay g (l, m, r) = ((g (l, r)).1, m, (g (l, r)).2) :=
  HeavyRouting23.relay_action g l m r

example (k r : ℕ) (x : Fin k → ℤ) (s : Finset (Fin k → ℤ))
    (hl : ∀ y ∈ s, ∀ i, x i - (r : ℤ) ≤ y i)
    (hu : ∀ y ∈ s, ∀ i, y i ≤ x i + (r : ℤ)) :
    s.card ≤ (2 * r + 1) ^ k :=
  LatticeDepth13.box_card_bound k r x s hl hu

example (a b : ℕ) (h : a ≠ b) :
    LinearSynth11.nearestCost a b = 0 ↔ a + 1 = b ∨ b + 1 = a :=
  LinearSynth11.zero_nearestCost_iff a b h

example {A B : Type} (e : A ≃ B) (gates : List (A × A)) :
    Mlqm24.relabel e.symm (Mlqm24.relabel e gates) = gates :=
  Mlqm24.restore_block e gates

example (a g r n q : ℝ) :
    RoutingRl19.update a g r n q - (r + g * n) = (1 - a) * (q - (r + g * n)) :=
  RoutingRl19.update_error a g r n q

example {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (e : A ≃ B) (weight : B → B → ℤ) (i j : A) :
    SwapLightcone24.laplacian (fun x y => weight (e x) (e y)) i j =
      SwapLightcone24.laplacian weight (e i) (e j) :=
  SwapLightcone24.laplacian_relabel e weight i j
