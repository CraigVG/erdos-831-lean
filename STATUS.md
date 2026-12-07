# Erdős 831 formalization

The target is the upstream Erdos831.h. Erdos831.lean excerpts the definitions from FormalConjectures/ErdosProblems/831.lean, FormalConjecturesForMathlib/Geometry/2d.lean and FormalConjecturesForMathlib/Data/Set/Triplewise.lean at 599cfdfc8758de33186b134b3da34563305b7e9c. Upstream open problems are omitted.

Setup in progress. Lean v4.33.1 and the corresponding upstream Mathlib revision are pinned. The first acceptance test is a clean build of the definitions and the upstream witness inequality. The next acceptance test is a proof for the five rational points, including the full set of radii in the upstream sphere definition. All six requested bounds remain unchecked. No final axiom reports or build benchmarks yet. No trusted-code shortcut used. No VM created.

Use the smallest five-point proof to decide how to handle the radical witnesses. Lower-bound certificate work follows the upper bounds. Stop expansion for review at one working day or 5,000 net lines without a usable proof. Cloud budget ceiling is $40.

Stage 1 completed. Lake fetched all 2,422 dependency-cache entries requested for the geometry imports. The first project build after cache download took 3.88 s wall time. Lean reported:
```
'Erdos831.h_le' depends on axioms: [propext, Classical.choice, Quot.sound]
```
This is the upstream witness inequality, without a concrete configuration.

Stage 2 checkpoint. Five points are complete. Five.lean proves cardinality, upstream general position, and exact equality of the radius count to four. Four explicit centers establish attainment. Geometry.lean derives the radius identity and determinant tests from Mathlib distance and collinearity. FiveArithmetic.lean also checks the individual squared radii with their multiplicities. Local incremental default build took 3.87 s; the geometry module was previously built. Kernel reduction only.

```
'Erdos831.Five.upper_five' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos831.Five.exact_count' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Six- and seven-point upper bounds and all universal lower bounds remain open in this repository.

Seven-point upper bound checked, using exact pairs of rationals for a + b√33 and the √3 scale on the vertical coordinate. The ordered triangle and quadruple tables reduce in the kernel. Incremental Lake build 7.94 s.

```
'Erdos831.Seven.upper_seven' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The converse inclusion for seven points is checked. Every listed squared radius occurs on a noncollinear triple. Each triple's Mathlib circumsphere realizes the corresponding radius, and the eight radii are distinct. Lake took 7.85 s after building the shared geometry module.

```
'Erdos831.Seven.exact_count' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Six-point upper bound checked. The coordinate proof uses the hyperbola parametrization and verifies squared parameters in a tower of two quadratic algebras. The proof checks positivity in the chosen real embedding, parameter injectivity, all forbidden quadruple products, and all triangle-radius identities. Incremental Lake module build 21 s.

```
'Erdos831.Six.upper_six' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Stage 2 complete. All three upper bounds and all three exact witness counts are kernel-checked. The default Lake build finished in 33.54 s with cached dependencies and earlier witness modules. Six-point attainment uses noncollinear triples and Mathlib circumspheres.

```
'Erdos831.Six.exact_count' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Stage 3 in progress. LowerFive.chord_rule proves that three distinct circles through two distinct fixed points cannot all have the same radius. LowerFive.exceptional_obstruction proves that the exceptional orbit's two polynomial equations admit no real A,B,C with A²,B² < 1 and A ≠ B. This is the elimination/positivity step only; obtaining these equations from an arbitrary configuration is still required. Lean reports only standard axioms for exceptional_obstruction (22 s incremental build). The archived Singular JSON stores decisions and timings but no polynomial multipliers.

In the first direct-coordinate certificate experiment, sequential saturation gave 160,964 bytes of intermediate identities for the first orbit, then timed out at 180 s before reaching the unit ideal. The script checks each emitted membership identity in Singular; this partial file is not Lean evidence. Switched to signed Laurent monomials. On the cloud VM, the 28 orbit certificates occupy 3,680 bytes in DirectionCases.lean. The module checked in 3.2 s (8.67 s including dependencies). The subsequent local theorem connects the checker to inconsistent systems of equations and guards:
```
'Erdos831.Laurent.toric_exclusion' depends on axioms: [propext, Classical.choice, Quot.sound]
```
An application to arbitrary five-point configurations still needs the geometric reduction, orbit coverage and the eight remaining representatives. FiniteRadii.lean establishes finiteness of the upstream radius set and the existence of a coloring from a cardinality bound.

The 28 direction exclusions now apply to actual labelled Euclidean configurations. Directions.lean derives the reflected-angle equation from equal sphere radii and a nonzero incircle determinant. Determinants.lean derives the required nonvanishing from noncollinearity and nonconcyclicity. Labelled.lean checks the incidence of every chord and supplies all signed equations and guards to the certificate checker.
```
'Erdos831.Laurent.impossible_toric_word' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The seven remaining nonexceptional representatives have twelve non-toric reduced systems. On the VM, all twelve polynomial contradictions in ReducedCases.lean checked with only standard axioms in 66.89 s total. The generator splits on linear pivot coefficients, including zero-coefficient cases, and emits identities checked by linear_combination and ring. These theorems concern the displayed reduced equations and guards. Transporting each actual configuration through the sign branches and to those particular input polynomials remains.

Coloring.lean constructs ten actual triangle circles and a legal three-colour word from an assumed admissible five-point counterexample. Reindex.lean transports a realization across orbit membership. Coordinates.lean proves the common coordinate-consistency equation, normalized coordinate recovery and the radius expression used during reduction.

All 59,049 named five-point colorings are covered by OrbitCoverage.lean. It recomputes the masks by vertex and colour permutations, checks all chord-legal words against their union, and returns orbit membership for each valid word. The accepted cloud module build took 296 s. The exceptional word now has a complete geometric obstruction in ExceptionalWord.lean, including the equal-circle centre sums, the unit-centre identities and the real contradiction.
```
'Erdos831.Laurent.orbit_coverage' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos831.Centers.impossible' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Stage 3 complete. The five-point equality is proved for the upstream h. A hypothetical counterexample yields a legal three-colour assignment. Orbit coverage and vertex reindexing put it in one of 36 cases. The proof closes 28 via signed direction equations, seven via the remaining geometric chart and polynomial certificates, and one via the real obstruction. The seven chart-level final theorems each report standard axioms.
```
'Erdos831.lower_five' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos831.h_five' depends on axioms: [propext, Classical.choice, Quot.sound]
```
The expensive enumeration module took 300 s in the final dependency build. Generated chart source is approximately 612 KiB. No sorry, new axioms or native_decide shortcuts occur in these proofs.

Stage 4 partial results. Lean proves the six-point deletion join for the 46 retained ordered local patterns. It also proves that in a configuration with at most four radii every five-point deletion has exactly the same radius set, and that both h(6) and h(7) are at least four. The join does not prove that all geometric deletions belong to the 46-order list.
```
'Erdos831.Join.six_join' depends on axioms: [propext, Quot.sound]
'Erdos831.all_five_deletions_use_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos831.four_le_h_six' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos831.four_le_h_seven' depends on axioms: [propext, Classical.choice, Quot.sound]
```

All five sampled ordered exclusions now have Lean-SMT kernel reconstructions using only the standard axioms, as measured in FEASIBILITY.md. These pilot theorems assume the solver constraints. The geometric implication needed for the six-point bound and the much larger seven-point reconstruction are open.

Final clean project build for the published proof sources (only a copyright comment changed afterward): 5 min 28.91 s, GNU time maximum RSS 19,480,496 KiB, exit code 0, with cached external dependencies. All five final declarations printed the three standard axioms. The build emitted tactic-style linter warnings in generated chart proofs.

The public proof repository is CraigVG/erdos-831-lean. The formal-conjectures fork branch erdos-831-small-cases contains only h_five. Its changed module passes the upstream warning-as-error build, and the upstream Lake test driver passed locally. The docstring links the proof; the formal_proof annotation must wait for an actual five-point Palomar entry. The existing four-point Szekeres entry is unrelated to this registration. Palomar requires a module-based Comparator package, metadata and repository-write authentication. No registry submission or upstream PR was opened.

Palomar submission package for the five-point equality. Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. The clean build took 5 min 19.40 s and reported 10,930,288 KiB maximum RSS. All 62 Lean sources have module headers. Challenge is 96 lines, 4,108 bytes and fixes all definitions. Palomar's intake parsers accepted the Comparator configuration and metadata. Sandboxed Lake Comparator returned “Your solution is okay!” and con-ron accepted the 49,731-declaration Solution export. The optional NanoDa replay was terminated at the host memory cap (69,559,616 KiB RSS); it produced no mathematical verdict. Palomar's binding policy treats such a capacity failure as advisory. No submission was sent.

```
'Erdos831.Palomar.h_five' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Six-point geometry, first checkpoint. For every five-point deletion of a hypothetical six-point counterexample, frame_of_deletion supplies the same four increasing radius values, actual incidence spheres, positive normalized distances and d01 = 1. Lean now proves the common-chord incircle implication, lifted circuit split and Grassmann–Plücker identity, the opposite-angle choice by q, all three pencil angle-addition branches, and strict monotonicity of crossed angle differences on the closed chord interval. The named geometric results depend on propext, Classical.choice and Quot.sound. These are sound constraint families; a link to the full emitted solver inputs and global coverage is still needed. No bulk exclusion replay has started.

Six-point geometric bridge. On Lean 4.35.0 the first archived query (word 0010120213, order 0123) now has an end-to-end implication from actual circle incidences to every one of its 437 solver assertions. The fixed sign ordering module checks the vertex permutations for the circuit and Grassmann–Plücker clauses. The quantified elimination theorem takes a proof of unsatisfiability as its remaining hypothesis and prints only the three standard axioms. The bridge module built in 5.6 s after its dependencies.

A Lean-SMT reconstruction on the submission's Lean 4.35.0 now discharges the first geometric bridge too. Erdos831.RankedPlane.impossible_0010120213_0123 excludes actual configurations with that ordered word. Replay and axiom check took 22.98 s, maximum RSS 3,455,392 KiB. The witness is reproducible by combining the first archived query with OrderedFiveProbe.lean. Sorted rank words, uniqueness of the rank on each triple, and four forbidden geometric patterns have been checked. The pentagon proof uses successive equal-radius centres to force one centre to coincide with a vertex on its circle.

Six-point deletion assembly. Lean proves six_of_local for the upstream h(6), assuming the five-point classification. The proof selects a canonical first deletion, inserts the omitted point, computes the five other projections from the same physical triangle ranks, and applies six_join. Its axiom report lists propext, Classical.choice and Quot.sound. The remaining computation concerns all 513 colour-pattern orbits (371 use all four colours), their geometric filters, and the 2,330 archived arithmetic exclusions. The nested Replay package pins the compatible Lean-SMT release; its first unconditional geometric exclusion is included.

Every archived five-point geometric implication checked on Lean 4.35.0: 2,330 unique cases, 2,330 valid axiom reports. Median per input 6.07 s, maximum 7.18 s, 2,234,612 KiB peak RSS; summed worker wall time 14,193.38 s. Bulk arithmetic replay started only after this complete set passed. Each arithmetic result is checked together with its geometric bridge and exported as a theorem of the common Excluded predicate.

The six-point replay exposed an equality-only case of cvc5's arithmetic sum-of-upper-bounds rule. The pinned reconstruction supplied a proof of equality where the conclusion required a non-strict inequality. Lean rejected it. The local reconstruction in Replay/SixReplay/EqualitySum.lean now derives the required inequality by le_of_eq. Both originally rejected cases for word 0010120311 (orders 1023 and 1032) then produced kernel-checked geometric exclusions with the three standard axioms.

The classification is now complete conditional on exactly the archived 2,330 geometric exclusions. Lean recomputes the 513 orbit masks and proves their union covers all 1,048,576 labelled words. The geometric prefilters and all 24 rank permutations reduce each surviving row to one of the 46 retained inputs or an entry in the rejected list. The final classification build with cached per-orbit modules used 59.65 s and peaked at 3,113,668 KiB after splitting the million-bit union into 17 blocks. The Lean kernel also accepted an assembly pilot importing 16 checked exclusions including a repaired equality-only sum.

```
'Erdos831.RankedPlane.Coverage.full' depends on axioms: [propext, Quot.sound]
'Erdos831.RankedPlane.lower_six_of_exclusions' depends on axioms: [propext, Classical.choice, Quot.sound]
```
