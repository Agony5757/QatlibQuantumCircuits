module

public import QatlibQuantumCircuits.Papers.Hopps25.Exclusion

/-!
# Exhausting the layers on at most four wires
-/

@[expose] public section

namespace QatlibQuantumCircuits.Hopps25.Exclusion

open BinaryCircuit CnotHoles23

variable {V : Type*} [Fintype V] [DecidableEq V]

instance apartDec (g f : Cnot V) : Decidable (Apart g f) := by
  unfold Apart Hits
  infer_instance

def candidates (es : List (Cnot V)) : Layers V :=
  es.flatMap fun g =>
    [g] :: ((es.filter (fun f => decide (Apart g f))).map (fun f => [g,f]))

theorem covers_four {G : SimpleGraph V} {es : List (Cnot V)} (hn : Fintype.card V ≤ 4)
    (he : ∀ i j, G.Adj i j → (i,j) ∈ es.map ends) : Covers G (candidates es) := by
  have ha (g : Cnot V) (h : G.Adj g.control g.target) : g ∈ es := by
    obtain ⟨f,hf,hg⟩ := List.mem_map.mp (he _ _ h)
    exact (ends_injective (show ends f = ends g from hg)) ▸ hf
  intro gs hn' hc hg
  have hl := hc.capacity
  match gs with
  | [] => contradiction
  | [g] =>
    exact List.mem_flatMap.mpr ⟨g,ha _ (hg g List.mem_cons_self),List.mem_cons_self⟩
  | [g,f] =>
    have hap := (List.pairwise_cons.mp hc).1 f List.mem_cons_self
    have hm := ha f (hg f (by simp))
    exact List.mem_flatMap.mpr ⟨g,ha _ (hg _ List.mem_cons_self),
      List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f,
        List.mem_filter.mpr ⟨hm,decide_eq_true hap⟩,rfl⟩)⟩
  | _ :: _ :: _ :: _ =>
    simp only [List.length_cons] at hl
    omega

end QatlibQuantumCircuits.Hopps25.Exclusion
