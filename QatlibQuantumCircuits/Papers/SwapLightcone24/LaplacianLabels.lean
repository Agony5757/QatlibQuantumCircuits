module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.EquivFin

/-! Graph Laplacian covariance under the wire-label permutations used in routing. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

@[expose] public section

open scoped BigOperators
namespace QatlibQuantumCircuits.SwapLightcone24

/-- Entry of the combinatorial Laplacian from a weighted adjacency function. -/
def laplacian {V R : Type*} [Fintype V] [DecidableEq V] [AddCommGroup R]
    (edge : V → V → R) (i j : V) : R :=
  (if i = j then ∑ k : V, edge i k else 0) - edge i j

/-- The weighted degree term and every matrix entry are transported under arbitrary finite
relabeling. -/
theorem laplacian_relabel {V W R : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] [AddCommGroup R]
    (index : W ≃ V) (edge : V → V → R) (i j : W) :
    laplacian (fun a b => edge (index a) (index b)) i j = laplacian edge (index i) (index j) := by
  unfold laplacian
  simp only [Equiv.apply_eq_iff_eq, index.sum_comp (edge (index i))]

/-- The sum of the diagonal Laplacian entries is preserved under the same reindexing. -/
theorem trace_relabel {V W R : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] [AddCommGroup R]
    (index : W ≃ V) (edge : V → V → R) :
    (∑ i : W, laplacian (fun a b => edge (index a) (index b)) i i) =
      ∑ j : V, laplacian edge j j := by
  simp only [laplacian_relabel]
  exact index.sum_comp (fun j => laplacian edge j j)

end QatlibQuantumCircuits.SwapLightcone24
