# Universal Linear Upper Bound `f(k) ≤ 13k` and Explicit Small-`k` Thresholds for the Bermond–Thomassen Conjecture

Standalone Lean 4.35.0 formalization over Mathlib establishing the universal linear upper bound

```text
2 * k - 1 ≤ f(k) ≤ 13 * k   (for all k ≥ 1)
```

together with the explicit small-`k` upper bounds `f(4) ≤ 16` and `f(5) ≤ 22` and the exact base
values `f(1) = 1`, `f(2) = 3`, and `f(3) = 5` for the Bermond–Thomassen extremal function `f(k)` on
vertex-disjoint directed cycles in finite simple loopless digraphs.

## Mathematical Context

For an integer `k ≥ 1`, let `f(k)` denote the least nonnegative integer `d` such that every
nonempty finite simple loopless directed graph `D` (where opposite arcs `u → v` and `v → u` are
permitted and form directed `2`-cycles, while self-loops and parallel arcs in the same direction are
excluded) with minimum out-degree `δ⁺(D) ≥ d` contains `k` pairwise vertex-disjoint directed
cycles. Because the complete symmetric digraph `K_{2k-1}^↔` has `2k - 1` vertices and out-degree
`2k - 2` at every vertex, yet any `k` vertex-disjoint directed cycles require at least `2k`
vertices, `f(k) ≥ 2k - 1` holds for all `k ≥ 1`.

- **The Bermond–Thomassen conjecture and exact small values**: J. C. Bermond and C. Thomassen
  (*J. Graph Theory* **5**(1), 1981, 1–43, `doi:10.1002/jgt.3190050102`) conjectured that
  `f(k) = 2k - 1` for every `k ≥ 1`. C. Thomassen (*Combinatorica* **3**(3–4), 1983, 393–396,
  `doi:10.1007/bf02579195`) proved that `f(k)` is finite for every `k` and established `f(2) = 3`.
  N. Lichiardopol, A. Pór, and J.-S. Sereni (*SIAM J. Discrete Math.* **23**(2), 2009, 979–992,
  `doi:10.1137/080715792`) proved `f(3) = 5` (see also Y. Bai and Y. Manoussakis,
  `arXiv:1805.02999`, 2018, for a shorter proof). As noted by S. Bessy, M. Muis, J.-S. Sereni,
  R. Steiner, and S. Wiederrecht (`arXiv:2608.12948`, 2026), the conjecture `f(k) = 2k - 1` remains
  open for all `k ≥ 4`.
- **Linear and asymptotic upper bounds**: N. Alon (*J. Combin. Theory Ser. B* **68**(2), 1996,
  167–178, `doi:10.1006/jctb.1996.0062`) established the first linear upper bound `f(k) ≤ 64k`.
  M. Bucić (*Discrete Math.* **341**(8), 2018, 2231–2236, `doi:10.1016/j.disc.2018.04.027`,
  `arXiv:1701.06364`) improved the universal all-`k` bound to `f(k) ≤ 18k` (along with
  `f(k) ≤ 15k + 30` for `k < 2^13` and `f(k) ≤ 12k` for `k ≤ 10`), noting in Section 4 that the
  method given there is unlikely to reduce the constant much below `16` without new ideas.
  J. Bang-Jensen, G. Wang, and Y. Wang (`arXiv:2610.11517`, 2026) proved the asymptotic bound
  `f(k) ≤ ⌈2k + 64 k^(3/4) √(log(4k))⌉` for `k ≥ 10^12`, establishing the fractional cycle-packing
  lower bound `ν*(D) ≥ δ⁺(D) / 2` (Theorem 5.2), bounded-incidence cycle distributions (Lemma 5.3),
  and potential-function cycle deletion (Lemma 5.4).
- **Related Palomar Registry entries**: Complementary entries cover undirected vertex-disjoint
  cycle thresholds (`PALOMAR-2026-10-29-000007`, Corrádi–Hajnal; `PALOMAR-2026-10-20-000003`,
  Erdős–Pósa), directed cycle packing and covering in structured digraphs
  (`PALOMAR-2026-12-09-000043`, `PALOMAR-2026-12-08-000012`, `PALOMAR-2026-12-08-000061`), and
  Menger's theorem (`PALOMAR-2026-10-15-000020`).
- **This formalization and scope boundary**:
  - Certifies the unconditional universal linear upper bound `f(k) ≤ 13 * k` for every integer
    `k ≥ 1` (`validOutDegreeThreshold_thirteen_mul`, `bermondThomassenNumber_le_thirteen_mul`),
    attainment of `f(k)` as a valid threshold (`validOutDegreeThreshold_bermondThomassenNumber_all`),
    and the two-sided sandwich `2 * k - 1 ≤ f(k) ≤ 13 * k` (`bermondThomassenNumber_bounds`),
    tightening Bucić's all-`k` bound `f(k) ≤ 18k` across all `k ≥ 1` (including the finite regime
    `k < 10^12` not covered by the asymptotic threshold `k ≥ 10^12` of `arXiv:2610.11517`).
  - Certifies the explicit small-`k` upper bounds `f(4) ≤ 16` and `f(5) ≤ 22`, the exact base
    thresholds `f(1) = 1`, `f(2) = 3`, and `f(3) = 5`, and equivalence between the canonical `Fin n`
    definition of `ValidOutDegreeThreshold` and quantification over arbitrary nonempty finite vertex
    types `V : Type` (`validOutDegreeThreshold_iff_univ`).
  - Out of scope: the Bermond–Thomassen conjecture `f(k) = 2 * k - 1` for `k ≥ 4`, the asymptotic
    bound `f(k) ≤ 2k + o(k)` for `k ≥ 10^12` of Bang-Jensen, Wang, and Wang (`arXiv:2610.11517`),
    and the one-arc-reversal relaxation of Bessy, Muis, Sereni, Steiner, and Wiederrecht
    (`arXiv:2608.12948`).

## Main Verified Theorems (`Challenge.lean`)

All 14 declarations below are stated in [`Challenge.lean`](Challenge.lean) using 8 elementary
public definitions over Mathlib primitives (with zero `sorry` in definitions and zero `_private`
constants) and proved in [`Solution.lean`](Solution.lean) (via `BermondThomassenDisjointCycles`)
with zero `sorry`, zero `native_decide`, and only the standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

| Declaration | Statement Summary |
| :--- | :--- |
| `BermondThomassenDisjointCycles.validOutDegreeThreshold_iff_univ` | `ValidOutDegreeThreshold k d` on nonempty `Fin n` is equivalent to quantification over all nonempty finite vertex types `V : Type` |
| `BermondThomassenDisjointCycles.bermondThomassenNumber_one` | Exact base value `bermondThomassenNumber 1 = 1` (`f(1) = 1`) |
| `BermondThomassenDisjointCycles.validOutDegreeThreshold_two_three` | Every nonempty finite simple loopless digraph with minimum out-degree `≥ 3` contains `2` vertex-disjoint directed cycles (Thomassen, 1983) |
| `BermondThomassenDisjointCycles.bermondThomassenNumber_two` | Exact value `bermondThomassenNumber 2 = 3` (`f(2) = 3`) |
| `BermondThomassenDisjointCycles.validOutDegreeThreshold_three_five` | Every nonempty finite simple loopless digraph with minimum out-degree `≥ 5` contains `3` vertex-disjoint directed cycles (Lichiardopol–Pór–Sereni, 2009) |
| `BermondThomassenDisjointCycles.bermondThomassenNumber_three` | Exact value `bermondThomassenNumber 3 = 5` (`f(3) = 5`) |
| `BermondThomassenDisjointCycles.validOutDegreeThreshold_four_sixteen` | Every nonempty finite simple loopless digraph with minimum out-degree `≥ 16` contains `4` vertex-disjoint directed cycles |
| `BermondThomassenDisjointCycles.bermondThomassenNumber_four_le_sixteen` | Explicit upper bound `bermondThomassenNumber 4 ≤ 16` (`f(4) ≤ 16`) |
| `BermondThomassenDisjointCycles.validOutDegreeThreshold_five_twentytwo` | Every nonempty finite simple loopless digraph with minimum out-degree `≥ 22` contains `5` vertex-disjoint directed cycles |
| `BermondThomassenDisjointCycles.bermondThomassenNumber_five_le_twentytwo` | Explicit upper bound `bermondThomassenNumber 5 ≤ 22` (`f(5) ≤ 22`) |
| `BermondThomassenDisjointCycles.validOutDegreeThreshold_thirteen_mul` | Universal linear threshold: for every `k ≥ 1`, every nonempty finite simple loopless digraph with minimum out-degree `≥ 13 * k` contains `k` vertex-disjoint directed cycles |
| `BermondThomassenDisjointCycles.bermondThomassenNumber_le_thirteen_mul` | Universal linear upper bound `bermondThomassenNumber k ≤ 13 * k` for all `k ≥ 1` (`f(k) ≤ 13k`) |
| `BermondThomassenDisjointCycles.validOutDegreeThreshold_bermondThomassenNumber_all` | For every `k ≥ 1`, `ValidOutDegreeThreshold k (bermondThomassenNumber k)` holds (attained threshold, non-vacuous `sInf`) |
| `BermondThomassenDisjointCycles.bermondThomassenNumber_bounds` | Unconditional two-sided sandwich `2 * k - 1 ≤ bermondThomassenNumber k ∧ bermondThomassenNumber k ≤ 13 * k` for all `k ≥ 1` |

## Module and Declaration Index

| Module | Verified Public Definitions and Declarations |
| :--- | :--- |
| `Challenge.lean` | Minimal public interface (`Digraph`, `Digraph.outNeighbors`, `Digraph.outDegree`, `Digraph.IsWalk`, `Digraph.IsCycle`, `Digraph.HasDisjointCycles`, `ValidOutDegreeThreshold`, `bermondThomassenNumber`) and all 14 compared theorem declarations |
| `BermondThomassenDisjointCycles/ChallengeDefs.lean` | Byte-identical mirror of `Challenge.lean`'s imports and 8 public definitions |
| `BermondThomassenDisjointCycles/Basic.lean` | `Digraph.reverse`, `Digraph.reverse_adj`, `Digraph.reverse_reverse`, `Digraph.induce`, `Digraph.mapEquiv`, `Digraph.inNeighbors`, `Digraph.inDegree`, `Digraph.mem_outNeighbors`, `Digraph.mem_inNeighbors`, `Digraph.not_mem_outNeighbors_self`, `Digraph.not_mem_inNeighbors_self`, `Digraph.outDegree_le_card_sub_one`, `Digraph.outNeighbors_reverse`, `Digraph.inNeighbors_reverse`, `Digraph.outDegree_reverse`, `Digraph.inDegree_reverse`, `Digraph.outDegree_mapEquiv`, `Digraph.sum_inDegree_eq_sum_outDegree`, `Digraph.IsWalk.append`, `Digraph.IsWalk.split`, `Digraph.IsWalk.getLast_eq`, `Digraph.IsWalk.map`, `Digraph.IsWalk.reverse_aux`, `Digraph.IsCycle.ne_nil`, `Digraph.IsCycle.nodup`, `Digraph.IsCycle.two_le_length`, `Digraph.IsCycle.map_injective`, `Digraph.reverseCycle`, `Digraph.mem_reverseCycle`, `Digraph.IsCycle.reverse`, `Digraph.exists_isCycle_le_of_closedWalk`, `Digraph.exists_isCycle_of_outDegree_pos`, `Digraph.exists_isCycle_of_inDegree_pos`, `Digraph.IsAcyclic`, `Digraph.exists_sink_of_isAcyclic`, `Digraph.exists_source_of_isAcyclic`, `Digraph.hasDisjointCycles_zero`, `Digraph.hasDisjointCycles_one_iff`, `Digraph.HasDisjointCycles.mono_k`, `Digraph.HasDisjointCycles.map_injective`, `Digraph.HasDisjointCycles.reverse`, `Digraph.hasDisjointCycles_reverse_iff`, `Digraph.mapEquiv_hasDisjointCycles_iff`, `Digraph.HasDisjointCycles.cons_of_disjoint`, `Digraph.HasDisjointCycles.add_of_disjoint`, `Digraph.HasDisjointCycles.of_coloring`, `Digraph.two_mul_le_card_of_hasDisjointCycles`, `completeDigraph`, `outDegree_completeDigraph`, `not_hasDisjointCycles_completeDigraph`, `validOutDegreeThreshold_iff_univ`, `HasDisjointCycles.of_validOutDegreeThreshold`, `two_mul_sub_one_le_of_validOutDegreeThreshold`, `bermondThomassenNumber_le_of_valid`, `validOutDegreeThreshold_bermondThomassenNumber`, `two_mul_sub_one_le_bermondThomassenNumber`, `validOutDegreeThreshold_one_one`, `bermondThomassenNumber_one` |
| `BermondThomassenDisjointCycles/MinCounterexampleOrder.lean` | `Digraph.exists_outRegular_subdigraph`, `Digraph.outDegree_induce_compl_ge`, `Digraph.IsCycle.induce_of_forall`, `Digraph.IsCycle.rotate_one`, `Digraph.IsCycle.rotate_to_head`, `Digraph.contractArc`, `Digraph.outDegree_contractArc`, `Digraph.exists_lift_isCycle_contractArc`, `Digraph.HasDisjointCycles.of_contractArc`, `exists_indep_of_card_sq_gt`, `exists_maximal_digon_packing`, `two_mul_sum_arcs_le_of_no_digon`, `exists_minOrder_outRegular_counterexample`, `inDegree_pos_and_common_inNeighbor`, `exists_minCounterexample_bounds_unconditional`, `exists_minCounterexample_bounds_oriented` |
| `BermondThomassenDisjointCycles/TwoDisjointCycles.lean` | `Digraph.IsCycle.three_le_length_of_no_digon`, `Digraph.IsCycle.length_le_card_of_subset`, `validOutDegreeThreshold_two_three`, `bermondThomassenNumber_two`, `hasDisjointCycles_two_of_two_defects_fin`, `hasDisjointCycles_two_of_two_defects` |
| `BermondThomassenDisjointCycles/ThreeDisjointCycles.lean` | `Digraph.IsWalk.exists_nodup_subwalk`, `IsCleanPath`, `exists_clean_subpath`, `exists_shortest_cycle_of_cycle_in_finset`, `exists_disjoint_cleanPaths_of_connectivity` (internal supporting lemma; not exposed in `Challenge.lean`), `validOutDegreeThreshold_three_five`, `bermondThomassenNumber_three` |
| `BermondThomassenDisjointCycles/FractionalCyclePacking.lean` | `two_mul_sum_ge_of_fractionalFVS`, `exists_cycle_distribution_le_two_div` (internal supporting lemmas; not exposed in `Challenge.lean`) |
| `BermondThomassenDisjointCycles/ProbabilisticSplittingAndDeletion.lean` | `SCALE128`, `mulUb128`, `fracUb128`, `powUb128Slow`, `powUb128Aux`, `powUb128`, `fastChoose`, `binomTailUb128`, `splitTotalUb128`, `checkSplit128`, `validOutDegreeThreshold_of_checkSplit128_uncond`, `validOutDegreeThreshold_of_checkSplit128_oriented`, `ValidOutDegreeThreshold.mono`, `validOutDegreeThreshold_thirteen_mul_of_ge_two_pow_nineteen` |
| `BermondThomassenDisjointCycles/FixedPointCert.lean` | `validOutDegreeThreshold_four_sixteen`, `validOutDegreeThreshold_five_twentytwo`, `bermondThomassenNumber_four_le_sixteen`, `bermondThomassenNumber_five_le_twentytwo`, `validOutDegreeThreshold_thirteen_mul_of_le_524288` |
| `BermondThomassenDisjointCycles/UniversalLinearBound.lean` | `validOutDegreeThreshold_thirteen_mul`, `bermondThomassenNumber_le_thirteen_mul`, `validOutDegreeThreshold_bermondThomassenNumber_all`, `bermondThomassenNumber_bounds` |
| `BermondThomassenDisjointCycles.lean` | Root library re-exporting all 9 submodules in `BermondThomassenDisjointCycles/` |
| `Solution.lean` | Thin top-level entry point re-exporting `BermondThomassenDisjointCycles` for Palomar Comparator |

## Building and Verifying

Requires Lean `v4.35.0` (managed automatically via `elan` and [`lean-toolchain`](lean-toolchain)).

```sh
lake exe cache get
lake build Challenge Solution
lake comparator --config comparator.json
```

## Provenance and Citations

### Formalized and Adapted Sources

- C. Thomassen, *Disjoint cycles in digraphs*, Combinatorica **3**(3–4) (1983), 393–396,
  `doi:10.1007/bf02579195`. Formalized in `validOutDegreeThreshold_two_three` and
  `bermondThomassenNumber_two` (`f(2) = 3`).
- N. Lichiardopol, A. Pór, and J.-S. Sereni, *A Step toward the Bermond–Thomassen Conjecture about
  Disjoint Cycles in Digraphs*, SIAM Journal on Discrete Mathematics **23**(2) (2009), 979–992,
  `doi:10.1137/080715792`. Formalized in `validOutDegreeThreshold_three_five` and
  `bermondThomassenNumber_three` (`f(3) = 5`), with Theorem 3 formalized internally as
  `hasDisjointCycles_two_of_two_defects`.
- Y. Bai and Y. Manoussakis, *On the number of vertex-disjoint cycles in digraphs*,
  `arXiv:1805.02999` (2018). Adapted in `BermondThomassenDisjointCycles/ThreeDisjointCycles.lean`.
- M. Bucić, *An improved bound for disjoint directed cycles*, Discrete Mathematics **341**(8)
  (2018), 2231–2236, `doi:10.1016/j.disc.2018.04.027` (`arXiv:1701.06364`). Adapted and tightened
  from `f(k) ≤ 18k` to `f(k) ≤ 13k` for all `k ≥ 1`, together with `f(4) ≤ 16` and `f(5) ≤ 22`.
- J. Bang-Jensen, G. Wang, and Y. Wang, *An asymptotic bound for the Bermond--Thomassen
  Conjecture*, `arXiv:2610.11517` (2026). Fractional cycle-packing and cycle-deletion ingredients
  (Theorem 5.2, Lemmas 5.3–5.4) adapted to establish `f(k) ≤ 13k` for all `k ≥ 2^19`.

### Background Literature and Related Formalizations

- J. C. Bermond and C. Thomassen, *Cycles in digraphs– a survey*, Journal of Graph Theory
  **5**(1) (1981), 1–43, `doi:10.1002/jgt.3190050102`.
- N. Alon, *Disjoint Directed Cycles*, Journal of Combinatorial Theory, Series B **68**(2) (1996),
  167–178, `doi:10.1006/jctb.1996.0062`.
- S. Bessy, M. Muis, J.-S. Sereni, R. Steiner, and S. Wiederrecht, *A relaxation of the
  Bermond-Thomassen conjecture*, `arXiv:2608.12948` (2026).
- Related Palomar Registry entries: `PALOMAR-2026-10-29-000007` (Juan Pablo Traverso Gianini, *The
  Corrádi–Hajnal theorem on vertex-disjoint cycles*), `PALOMAR-2026-10-20-000003` (Juan Pablo
  Traverso Gianini, *The Erdős–Pósa theorem for cycles*), `PALOMAR-2026-12-09-000043` (wispiANt,
  *Packing directed 4-cycles in Eulerian bipartite tournaments and regular tournaments*),
  `PALOMAR-2026-12-08-000012` (wispiANt, *A counterexample to the k = 4 case of Yuster's directed
  cycle conjecture*), `PALOMAR-2026-12-08-000061` (wispiANt, *Weighted directed-triangle covering:
  the 7/4 bound*), and `PALOMAR-2026-10-15-000020` (Juan Pablo Traverso Gianini, *Menger's theorem,
  Hamiltonian cycles, long cycles and pancyclicity*).

All Lean files in this repository were produced with agentic AI assistance under human supervision
by Toru Tanaka; see [`formalization.yaml`](formalization.yaml) for structured provenance,
automation, and review metadata.

## License

MIT — see [`LICENSE`](LICENSE).
