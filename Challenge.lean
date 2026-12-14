module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Pairwise
public import Mathlib.Order.Lattice.Nat

/-!
# Universal Linear Upper Bound and Explicit Small-k Thresholds for the Bermond–Thomassen Conjecture

This challenge file specifies 14 compared theorems on the Bermond–Thomassen extremal function `f(k)`,
the minimum out-degree threshold guaranteeing `k` pairwise vertex-disjoint directed cycles in every
nonempty finite simple loopless digraph:

- **Interface equivalence**:
  - `validOutDegreeThreshold_iff_univ`
- **Exact small-`k` thresholds (`k = 1, 2, 3`)**:
  - `bermondThomassenNumber_one` (`f(1) = 1`)
  - `validOutDegreeThreshold_two_three`, `bermondThomassenNumber_two` (`f(2) = 3`)
  - `validOutDegreeThreshold_three_five`, `bermondThomassenNumber_three` (`f(3) = 5`)
- **Explicit small-`k` upper bounds (`k = 4, 5`)**:
  - `validOutDegreeThreshold_four_sixteen`, `bermondThomassenNumber_four_le_sixteen` (`f(4) ≤ 16`)
  - `validOutDegreeThreshold_five_twentytwo`, `bermondThomassenNumber_five_le_twentytwo` (`f(5) ≤ 22`)
- **Universal linear upper bound and two-sided sandwich (`k ≥ 1`)**:
  - `validOutDegreeThreshold_thirteen_mul` (`∀ k ≥ 1, ValidOutDegreeThreshold k (13 * k)`)
  - `bermondThomassenNumber_le_thirteen_mul` (`f(k) ≤ 13 * k`)
  - `validOutDegreeThreshold_bermondThomassenNumber_all` (`ValidOutDegreeThreshold k (f(k))`)
  - `bermondThomassenNumber_bounds` (`2 * k - 1 ≤ f(k) ∧ f(k) ≤ 13 * k`)

## Scope and definition notes

- `Digraph V` models finite simple loopless directed graphs on vertex type `V`: self-loops and
  parallel arcs in the same direction are disallowed, while opposite arcs `u → v` and `v → u`
  (digons) are permitted and form directed cycles of length `2`.
- `ValidOutDegreeThreshold k d` quantifies over nonempty canonical vertex sets `Fin n` (`0 < n`) so
  that `bermondThomassenNumber k := sInf { d : ℕ | ValidOutDegreeThreshold k d }` avoids universe
  parameters. `validOutDegreeThreshold_iff_univ` proves equivalence with quantification over all
  nonempty finite vertex types `V : Type` with `[Fintype V] [Nonempty V]`.
- `validOutDegreeThreshold_bermondThomassenNumber_all` certifies that for every `k ≥ 1`, the set
  `{ d : ℕ | ValidOutDegreeThreshold k d }` is nonempty and `bermondThomassenNumber k` attains the
  minimum out-degree threshold (ruling out any `Nat.sInf ∅ = 0` vacuity).
- Scope boundary: the Bermond–Thomassen conjecture `f(k) = 2 * k - 1` remains open for all `k ≥ 4`,
  and the asymptotic bound `f(k) ≤ 2k + o(k)` for sufficiently large `k` is not formalized here.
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

/-- Equivalence between `ValidOutDegreeThreshold k d` on canonical `Fin n` vertex sets (`0 < n`)
and quantification over arbitrary nonempty finite vertex types `V : Type`. -/
theorem validOutDegreeThreshold_iff_univ (k d : ℕ) :
    ValidOutDegreeThreshold k d ↔
      ∀ (V : Type) [Fintype V] [Nonempty V] (D : Digraph V),
        (∀ v, d ≤ D.outDegree v) → D.HasDisjointCycles k := by
  sorry

/-- Exact base case `f(1) = 1`. -/
theorem bermondThomassenNumber_one : bermondThomassenNumber 1 = 1 := by
  sorry

/-- Thomassen (1983): every nonempty finite simple loopless digraph with minimum out-degree at least
`3` contains `2` pairwise vertex-disjoint directed cycles. -/
theorem validOutDegreeThreshold_two_three : ValidOutDegreeThreshold 2 3 := by
  sorry

/-- Exact value `f(2) = 3` (Thomassen, 1983). -/
theorem bermondThomassenNumber_two : bermondThomassenNumber 2 = 3 := by
  sorry

/-- Every nonempty finite simple loopless digraph with minimum out-degree at least `5` contains `3`
pairwise vertex-disjoint directed cycles (Lichiardopol–Pór–Sereni, 2009; Bai–Manoussakis, 2018). -/
theorem validOutDegreeThreshold_three_five : ValidOutDegreeThreshold 3 5 := by
  sorry

/-- Exact value `f(3) = 5` (Lichiardopol–Pór–Sereni, 2009). -/
theorem bermondThomassenNumber_three : bermondThomassenNumber 3 = 5 := by
  sorry

/-- Every nonempty finite simple loopless digraph with minimum out-degree at least `16` contains `4`
pairwise vertex-disjoint directed cycles. -/
theorem validOutDegreeThreshold_four_sixteen : ValidOutDegreeThreshold 4 16 := by
  sorry

/-- Explicit upper bound `f(4) ≤ 16`. -/
theorem bermondThomassenNumber_four_le_sixteen : bermondThomassenNumber 4 ≤ 16 := by
  sorry

/-- Every nonempty finite simple loopless digraph with minimum out-degree at least `22` contains `5`
pairwise vertex-disjoint directed cycles. -/
theorem validOutDegreeThreshold_five_twentytwo : ValidOutDegreeThreshold 5 22 := by
  sorry

/-- Explicit upper bound `f(5) ≤ 22`. -/
theorem bermondThomassenNumber_five_le_twentytwo : bermondThomassenNumber 5 ≤ 22 := by
  sorry

/-- Every nonempty finite simple loopless digraph with minimum out-degree at least `13 * k`
(`k ≥ 1`) contains `k` pairwise vertex-disjoint directed cycles. -/
theorem validOutDegreeThreshold_thirteen_mul :
    ∀ k : ℕ, 1 ≤ k → ValidOutDegreeThreshold k (13 * k) := by
  sorry

/-- Universal linear upper bound `f(k) ≤ 13 * k` on the Bermond–Thomassen extremal function
for every integer `k ≥ 1`. -/
theorem bermondThomassenNumber_le_thirteen_mul (k : ℕ) (hk : 1 ≤ k) :
    bermondThomassenNumber k ≤ 13 * k := by
  sorry

/-- For every `k ≥ 1`, the Bermond–Thomassen extremal threshold `f(k)` is well-defined and valid:
every nonempty finite simple loopless digraph with minimum out-degree at least
`bermondThomassenNumber k` contains `k` pairwise vertex-disjoint directed cycles. -/
theorem validOutDegreeThreshold_bermondThomassenNumber_all (k : ℕ) (hk : 1 ≤ k) :
    ValidOutDegreeThreshold k (bermondThomassenNumber k) := by
  sorry

/-- Unconditional two-sided sandwich `2 * k - 1 ≤ f(k) ≤ 13 * k` for every integer `k ≥ 1`. -/
theorem bermondThomassenNumber_bounds (k : ℕ) (hk : 1 ≤ k) :
    2 * k - 1 ≤ bermondThomassenNumber k ∧ bermondThomassenNumber k ≤ 13 * k := by
  sorry

end BermondThomassenDisjointCycles
