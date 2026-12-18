# Non-uniqueness of optimal 8-point distance configurations (Erdős Problem 91, n = 8)

[![CI](https://github.com/nyapicom/erdos91-eight/actions/workflows/ci.yml/badge.svg)](https://github.com/nyapicom/erdos91-eight/actions/workflows/ci.yml)

A Lean 4 + Mathlib formalization of the `n = 8` case of Erdős Problem 91. The selected theorem
`Erdos91Eight.erdos_91_eight` (`¬ UniqueMinimizer 8`) proves that optimal `8`-point
configurations in `ℝ²` (those minimizing the number of distinct pairwise distances) are not unique
up to similarity—its formal conclusion specifies neither the minimum distance count nor explicit
witnesses. Separately, the accompanying proof development (`Erdos91Eight/Proof.lean`) establishes
that the minimum number of distinct pairwise Euclidean distances determined by `8` points in `ℝ²`
is `4` (`minimalDistinctDistances_eight_eq_four`) and that an `8`-point patch of the triangular
lattice (`triGrid8Set`) and the vertices of a regular octagon (`oct8Set`) are two non-similar
optimal configurations achieving `4` distinct distances, from which `Solution.lean` deduces
`¬ UniqueMinimizer 8`.

| Lean | Statement | Source |
|---|---|---|
| `Erdos91Eight.erdos_91_eight` | `¬ UniqueMinimizer 8` | Erdős (1987), p. 171 |

The statement is `Erdos91.erdos_91.variants.eight` in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/91.lean),
with that repository's `distanceSet`, `distinctDistances`, `minimalDistinctDistances`,
`IsOptimal`, `DilationEquivSimilar`, `UniqueMinimizer`, and notation `ℝ²` repeated in
`Challenge.lean` so that the statement depends on Mathlib only.

## Files

- `Challenge.lean`: the definitions, notation, and advertised statement `Erdos91Eight.erdos_91_eight`,
  with `sorry`.
- `Solution.lean`: proves `Erdos91Eight.erdos_91_eight` from `Erdos91Eight`.
- `Erdos91Eight/Basic.lean`: the definitions and notation, repeated verbatim from `Challenge.lean`
  for the proof development.
- `Erdos91Eight/Plane.lean`: planar coordinate frames (`exists_plane_coords`, `exists_plane_frame`),
  the 4-point Cayley–Menger determinant (`cayleyMengerPoly`, `cayleyMengerPoly_eq_zero`),
  Heron determinant identity (`four_mul_plane_det_sq`), trilateration uniqueness
  (`eq_of_dist_sq_eq_three`), similarity extension from proportional distance matrices
  (`exists_dilationEquiv_of_dist_mul`), and crossing / cycle obstructions for planar diameter
  graphs (`diam_orient_neg`, `diam_edges_cross`, `diam_no_even_cycle`,
  `diam_odd_cycle_outside_indep`, `diam_odd_cycle_no_chord`, `diam_odd_cycle_outside_unique`)
  in namespace `Erdos91Eight.PlaneGeom`.
- `Erdos91Eight/SimpleGraph.lean`: leaf existence (`forest_exists_deg_le_one`) and independence
  number bound `|S| ≤ 2 |I|` (`forest_exists_indep_half`) for finite acyclic induced subgraphs,
  in namespace `Erdos91Eight.Graph`.
- `Erdos91Eight/Proof.lean`: the two explicit 8-point constructions (`triGrid8Set`, `oct8Set`),
  the diameter-graph size-4 independent set lemma (`diam_exists_indep_four`), classification of
  6 canonical 2-distance `K₄` seeds (`k4_classify_canonical`, `eight_pts_has_canonical_seed`),
  exact quadratic-ring arithmetic (`Z3`, `ZPhi`), elimination of all 6 seeds for 8-point
  3-distance sets (`no_eight_of_square` through `no_eight_of_compP3`), and
  `four_le_distinctDistances_of_card_eight` / `minimalDistinctDistances_eight_eq_four`.
- `comparator.json`: the declarations that `lake comparator` checks between `Challenge` and
  `Solution`.
- `formalization.yaml`: provenance, sources, automation, and fidelity notes.

## Proof outline

1. **Two non-similar 8-point sets with at most 4 distinct distances (`triGrid8Set_card_and_dists`,
   `oct8Set_card_and_dists`, `not_dilationEquivSimilar_triGrid8_oct8`,
   `minimalDistinctDistances_eight_le_four`).**
   - `triGrid8Set` consists of 8 points of the unit triangular lattice (a regular hexagon, its
     center, and one adjacent vertex), with squared distances in `{1, 3, 4, 7}` (checked over `ℤ`
     via `4 * dist² ∈ {4, 12, 16, 28}` by `decide`) and containing a unit equilateral triangle.
   - `oct8Set` consists of the 8 vertices of the unit regular octagon `(±1, 0), (0, ±1),
     (±√2/2, ±√2/2)`, with squared distances in `{2 − √2, 2, 2 + √2, 4}` (checked over `ℤ[√2]`
     via `2 * dist²` by `decide`) and containing no equilateral triangle (`octDistSqZ2_no_equilateral`).
   - Because any `DilationEquiv` scales all distances by a positive constant, it preserves
     equilateral triangles; hence `¬ DilationEquivSimilar triGrid8Set oct8Set` and
     `minimalDistinctDistances ℝ² 8 ≤ 4`.
2. **Diameter graph independent set of size 4 (`diam_exists_indep_four`).**
   For an 8-point set `A ⊂ ℝ²` with maximum distance `D > 0`, let `G_D` be the graph connecting
   pairs at distance `D`. Vertex-disjoint diameter segments cross strictly in their interiors
   (`diam_orient_neg`, `diam_edges_cross`). Consequently `G_D` has no even cycle
   (`diam_no_even_cycle`), no diameter edge vertex-disjoint from an odd cycle
   (`diam_odd_cycle_outside_indep`), no chord in an odd cycle (`diam_odd_cycle_no_chord`), and
   every vertex outside an odd cycle has at most one neighbor on it
   (`diam_odd_cycle_outside_unique`). If `G_D` is acyclic, `forest_exists_indep_half` gives an
   independent set of size `≥ 4`; otherwise any cycle in `G_D` is odd (`diam_no_even_cycle`)
   and automatically chordless (`diam_odd_cycle_no_chord`): for `C₃` all `4` points come from
   outside the cycle (`U.card = 5 ≥ 4`), while for `C₅` and `C₇` vertices outside the cycle are
   combined with non-adjacent vertices on the cycle to yield an independent set of size `4`.
3. **Reduction to six canonical 2-distance `K₄` seeds (`k4_classify_canonical`,
   `eight_pts_has_canonical_seed`).**
   Assuming `distinctDistances A ≤ 3`, the maximum distance `D` is strictly larger than the
   other distances (since a 4-point set cannot have only 1 distance, checked via
   `cayleyMengerPoly_eq_zero`), so rescaling puts all pairwise squared distances of `A` in
   `{1, s, t}` (`1 < s < t`) with the size-4 independent set `Q ⊆ A` using only `{1, s}`.
   Classifying `Q` splits cleanly into two steps:
   - *64-case combinatorial and polynomial-sign check (`k4Valid_eq_true` by `decide`):*
     On all `64` edge 2-colorings of `K₄`, `k4Valid` inspects `k4Classify pat`. For every
     unmatched coloring (`none`), `decide` verifies that the Cayley–Menger polynomial
     `cmCub` in `u = s − 1` over `ℤ` has strictly positive constant term (`0 < c.1`) and
     non-negative higher coefficients (`0 ≤ c.2.1`, `0 ≤ c.2.2.1`, `0 ≤ c.2.2.2`), which
     excludes any positive root `u > 0` (`s > 1` is impossible via `cmCub_eval` and
     `cayleyMengerPoly_eq_zero`). For every matched coloring (`some (k, σ)`), `decide` verifies
     that `permFun σ` is an injective relabeling pulling back the coloring to one of the six
     canonical edge templates `seedPat k` (`k ∈ Fin 6`).
   - *Algebraic and geometric case analysis (`k4_classify_canonical`):*
     For each of the six matched templates `k = 0..5`, `k4_classify_canonical` substitutes the
     template's squared distances into `cayleyMengerPoly_eq_zero (q 0) (q 1) (q 2) (q 3)` and
     solves the resulting equation (under `1 < s`) for the exact value of `s`:
     `seedSquare` (`s = 2`), `seedRhombus` (`s = 3`), `seedTriCenter` (`s = 3`),
     `seedPent4` (`s = φ²`), `seedKite` (`s = 2 + √3`), and `seedCompP3` (`s = 2 + √3`).
     It then verifies the positive Heron determinant condition showing the first three relabeled
     points `q 0, q 1, q 2` are non-collinear before extending the distance-preserving bijection
     to a planar isometry via `exists_isometry_of_sq_dist_eq` (`exists_dilationEquiv_of_dist_mul`).
     `eight_pts_has_canonical_seed` first rescales `A` to `A₁` (by `1 / d₁`) and then applies the
     isometry `f` from `k4_classify_canonical` to map `A₁` onto an 8-point set `A'` containing one
     of these six canonical coordinate seeds for the six elimination lemmas below (which use those
     exact values of `s`).
4. **Exact elimination of all six seeds (`no_eight_of_square` through `no_eight_of_compP3`,
   `four_le_distinctDistances_of_card_eight`).**
   For each seed `Q` and every remaining point `p ∈ A' \ Q`, the squared distances from `p` to
   the four seed points give closed-form Cartesian coordinate expressions (`(x, y)` for five seeds;
   `x` alone for `seedPent4`, eliminating `y` into the quadratic relation) together with one linear
   and one quadratic polynomial equation in `u = t − s > 0` over `ℤ` (for `seedSquare`,
   `seedRhombus`, `seedTriCenter`), `ℤ[φ]` (`ZPhi`, for `seedPent4`), or `ℤ[√3]` (`Z3`, for
   `seedKite`, `seedCompP3`).
   - Across all `3⁴ = 81` distance tuples `(k₀, k₁, k₂, k₃) ∈ (Fin 3)⁴`, a decidable
     no-common-positive-root certificate (`linQuadNoPosRoot`, `linQuadPhiNoPosRoot`,
     `linQuadZ3NoPosRoot`, checking coefficient-sign conditions and nonzero resultant) verified by
     `decide` rules out all tuples with no common root `u > 0`.
   - For `seedPent4`, `pent4Filter_decide` rules out every tuple with `k₁ ≠ k₂`, forcing all
     remaining points `p ∈ A' \ Q` onto the vertical bisector `x = 1 / 2`; having `|A' \ Q| = 4`
     collinear points with squared distances in `{1, s, t}` forces `s = 4`
     (`four_collinear_sq_ratio`), contradicting `s = φ² = (3 + √5) / 2`.
   - For the remaining five seeds, the surviving candidate points map into 3 buckets
     (`false_of_three_buckets`) with at most one point of `A' \ Q` per bucket:
     `seedTriCenter` has 3 singleton buckets, `seedKite` and `seedCompP3` have 2 singleton buckets
     and 1 incompatible pair (`eq_of_mem_pair_gt`, `d² > t`), `seedRhombus` has 3 incompatible
     pairs, and `seedSquare` uses 2 buckets (each incompatible pair ruled out by `eq_of_mem_pair_gt`
     and the two distinct positive roots of `u² = 3` vs. `u² = 2u + 6` cannot coexist). By the
     pigeonhole principle, `|A' \ Q| = 4` is impossible.
5. **Conclusion (`minimalDistinctDistances_eight_eq_four`, `erdos_91_eight`).**
   `Erdos91Eight/Proof.lean` proves `triGrid8Set_card_and_dists`, `oct8Set_card_and_dists`,
   `not_dilationEquivSimilar_triGrid8_oct8`, `four_le_distinctDistances_of_card_eight`, and
   `minimalDistinctDistances_eight_eq_four` (`minimalDistinctDistances ℝ² 8 = 4`).
   `Solution.lean` assembles `IsOptimal triGrid8Set 8` and `IsOptimal oct8Set 8` from those
   results and concludes `Erdos91Eight.erdos_91_eight` (`¬ UniqueMinimizer 8`, whose formal
   statement asserts non-uniqueness up to similarity without specifying the minimum count `4` or
   the witnesses).

The proof was planned and written directly without consulting a published proof of the `n = 8`
case.

## Contributions and provenance

- **nyapicom** (human; author and maintainer) designed and directs Aquifer, the tool the agents
  used (a store of Lean-verified results for AI provers, with search, elaboration feedback, and an
  axiom audit), and designed and directed the working method under which this proof was produced:
  the rule for choosing the target statement, the plan / subagent / check loop, and the
  verification and review steps before submission. nyapicom decided to submit this result. nyapicom
  did not plan the proof or write the Lean code.
- **Gemini 4 Neon (High)** (Google), as an agent in Antigravity CLI using Aquifer, chose the target
  by that rule, planned the proof, wrote the Lean proof (`Erdos91Eight/Proof.lean`,
  `Erdos91Eight/SimpleGraph.lean`, `Solution.lean`, and the Cayley–Menger, similarity-extension,
  and diameter-graph sections of `Erdos91Eight/Plane.lean`), and checked it.
- **Claude Opus 5.5** (Anthropic), in earlier Aquifer dogfooding sessions in Claude Code, wrote the
  reused planar coordinate-frame lemmas (`exists_plane_coords`, `eq_zero_of_two_linear`,
  `exists_plane_frame`) in `Erdos91Eight/Plane.lean`.

See `formalization.yaml` for details. No human has reviewed the proof mathematically; Lean's
kernel checks it, and Comparator checks that the solution proves exactly the statement of
`Challenge.lean` with the standard axioms only.

## Building

```text
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh   # Linux with bubblewrap
```

Lean `v4.36.0`, Mathlib `v4.36.0`. The layout and checks come from
[PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate). Submission form:
https://submit.palomar-registry.org/

## License

Apache-2.0 (see `LICENSE`).
