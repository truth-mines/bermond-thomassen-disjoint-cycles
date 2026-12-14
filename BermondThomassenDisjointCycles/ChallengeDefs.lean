module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Pairwise
public import Mathlib.Order.Lattice.Nat

/-!
# Shared Definitions for Vertex-Disjoint Directed Cycles and the Bermond–Thomassen Function

This module mirrors the imports and public definitions of `Challenge.lean` byte-for-byte
so that `Solution.lean` proves declarations with definitionally identical types
while keeping `Challenge.lean` free of project-local imports.
-/

@[expose] public section

namespace BermondThomassenDisjointCycles

/-- A simple loopless directed graph on vertex type `V`. Counter-parallel arcs (digons) are
permitted and form directed cycles of length `2`. -/
structure Digraph (V : Type*) where
  Adj : V → V → Prop
  loopless : ∀ v, ¬ Adj v v

namespace Digraph

variable {V : Type*}

/-- Finite set of out-neighbors of `v` in `D`. -/
noncomputable def outNeighbors [Fintype V] (D : Digraph V) (v : V) : Finset V :=
  open Classical in
  Finset.univ.filter (fun w => D.Adj v w)

/-- Out-degree `d⁺_D(v)` of `v` in `D`. -/
noncomputable def outDegree [Fintype V] (D : Digraph V) (v : V) : ℕ :=
  (D.outNeighbors v).card

/-- `D.IsWalk u v l` asserts that `l` is the list of step targets of a directed walk from `u` to
`v` in `D` (of arc length `l.length`). -/
def IsWalk (D : Digraph V) : V → V → List V → Prop
  | u, v, [] => u = v
  | u, v, w :: l => D.Adj u w ∧ D.IsWalk w v l

/-- `D.IsCycle c` asserts that `c` is the vertex list of a simple directed cycle in `D`. -/
def IsCycle (D : Digraph V) (c : List V) : Prop :=
  match c with
  | [] => False
  | u :: t => (u :: t).Nodup ∧ D.IsWalk u u (t ++ [u])

/-- `D.HasDisjointCycles k` asserts that `D` contains `k` pairwise vertex-disjoint simple directed
cycles. -/
def HasDisjointCycles (D : Digraph V) (k : ℕ) : Prop :=
  ∃ cs : List (List V), cs.length = k ∧ (∀ c ∈ cs, D.IsCycle c) ∧ cs.Pairwise List.Disjoint

end Digraph

/-- `ValidOutDegreeThreshold k d` holds when every nonempty finite simple loopless digraph with
minimum out-degree at least `d` contains `k` pairwise vertex-disjoint directed cycles. -/
def ValidOutDegreeThreshold (k d : ℕ) : Prop :=
  ∀ (n : ℕ) (_ : 0 < n) (D : Digraph (Fin n)),
    (∀ v, d ≤ D.outDegree v) → D.HasDisjointCycles k

/-- The Bermond–Thomassen extremal function `f(k)`: the least `d : ℕ` such that every nonempty
finite simple loopless digraph with minimum out-degree at least `d` contains `k` pairwise
vertex-disjoint directed cycles. -/
noncomputable def bermondThomassenNumber (k : ℕ) : ℕ :=
  sInf { d : ℕ | ValidOutDegreeThreshold k d }

end BermondThomassenDisjointCycles
