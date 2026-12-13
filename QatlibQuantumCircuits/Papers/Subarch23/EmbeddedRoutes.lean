module

public import Mathlib.Combinatorics.SimpleGraph.Metric

/-! Routing paths of a subarchitecture survive in the containing architecture. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

@[expose] public section

namespace QatlibQuantumCircuits.Subarch23

/-- Every concrete finite walk maps along a subarchitecture graph embedding without changing
its length. -/
theorem route_length {A B : Type*} {source : SimpleGraph A} {target : SimpleGraph B}
    (incl : source ↪g target) {a b : A} (route : source.Walk a b) :
    (route.map incl.toHom).length = route.length :=
  SimpleGraph.Walk.length_map incl.toHom route

/-- The distance in the containing graph is bounded above by any such subarchitecture walk
length. -/
theorem containing_distance_le {A B : Type*} {source : SimpleGraph A} {target : SimpleGraph B}
    (incl : source ↪g target) {a b : A} (route : source.Walk a b) :
    target.dist (incl a) (incl b) ≤ route.length := by
  rw [← route_length incl route]
  exact SimpleGraph.dist_le (route.map incl.toHom)

end QatlibQuantumCircuits.Subarch23
