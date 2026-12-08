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

## Hive handoff for the six-point exclusion replay (2026-12-07)

The Palomar five-point submission uses commit `6eebec5de91d6a05bb7a5057eb5d4f43833b60c4`. The current six-point classification proves that the 2,330 named exclusions imply the lower bound. A finished equality requires the final two axiom reports below.

The dedicated VM is `erdos831-h6-replay-20261207` in `us-central1-c`, project `plexus-168819`. It is an n2-highmem-48 spot instance with 48 vCPUs, 384 GiB RAM, 44 Lean replay workers and a four-hour maximum running duration. The separately attached 250 GiB balanced persistent disk is `erdos831-order-replay-20261207`, mounted at `/work/erdos831-replay-volume`. The private checkpoint location is `gs://plexus-168819-erdos831-h6/run-20261207/`. The bucket-writer service account is `erdos831-h6-replay@plexus-168819.iam.gserviceaccount.com`.

Read the latest published counts and timestamp from any authenticated machine.

```sh
gcloud storage cat gs://plexus-168819-erdos831-h6/run-20261207/progress.json
gcloud storage ls gs://plexus-168819-erdos831-h6/run-20261207/logs/
gcloud compute instances describe erdos831-h6-replay-20261207 --zone=us-central1-c --project=plexus-168819 --format='value(status,lastStartTimestamp,lastStopTimestamp)'
```

The systemd unit `erdos831-h6.service` runs independently of SSH and starts on boot. It skips verified receipts on the proof disk, retries rejected reconstructions with the equality-sum rule and combines all 2,330 exclusions. Every completed shard contains up to 16 source files, their proof objects, axiom logs and timing receipts. The corresponding JSONL is individually readable under `shards/`. A completed run uploads `final-axioms.txt` and `verified-sources.tar.zst`, then powers down the dedicated VM. The separate proof disk and private GCS objects persist. A failed run records `logs/driver-error.log`. If preempted, check progress and the remaining stage budget, then restart the same VM.

```sh
gcloud compute instances start erdos831-h6-replay-20261207 --zone=us-central1-c --project=plexus-168819
gcloud compute ssh erdos831-h6-replay-20261207 --zone=us-central1-c --project=plexus-168819 --command='systemctl status erdos831-h6 --no-pager; journalctl -u erdos831-h6 -n 12 --no-pager'
```

To collect a successful assembly, verify both declarations in the published axiom report, then install the generated sources in the nested Replay package on the Hive Mac. Keep the archive and receipts outside Git. The commands assume the shell starts at the proof repository root.

```sh
gcloud storage cat gs://plexus-168819-erdos831-h6/run-20261207/final-axioms.txt
mkdir -p .lake/hive-h6
gcloud storage cp gs://plexus-168819-erdos831-h6/run-20261207/verified-sources.tar.zst .lake/hive-h6/
tar --zstd -xf .lake/hive-h6/verified-sources.tar.zst -C Replay SixReplay SixReplay.lean
gcloud storage cp gs://plexus-168819-erdos831-h6/run-20261207/checked.jsonl .lake/hive-h6/
```

The mathematical deliverables are `Erdos831.lower_six : 5 ≤ h 6` and `Erdos831.h_six : h 6 = 5`. Both must print exactly `[propext, Classical.choice, Quot.sound]`. The checked-source route on a cloud build host is `cd Replay && lake exe cache get && LEAN_NUM_THREADS=8 lake build SixReplay`. To assemble already-compiled shards on the prepared VM, restart the unit with `sudo systemctl start --no-block erdos831-h6.service`. Its driver invokes `scripts/check_six_result.py` with the archived transcript and replay directory. The assembly checks every source hash, compiles 146 group proofs, compiles the equality, then imports the final module in a fresh Lean process.

If restoring the proof objects into an empty replay directory on a prepared Linux VM, download `shards/*.tar.zst` to temporary storage, unpack each archive at `/work/erdos831-replay-volume/replay`, and rebuild `checked.jsonl` by concatenating `shards/shard-*.jsonl` there. Keep the pinned runtime and EqualitySum module on the persistent disk. Restart the unit to check remaining cases.

After collecting the artifacts, delete only the dedicated VM and its proof disk. The boot disk is auto-deleted with the VM. Verify that both filtered listings are empty. The GCS bucket must survive for the Hive handoff.

```sh
gcloud compute instances delete erdos831-h6-replay-20261207 --zone=us-central1-c --project=plexus-168819 --quiet
gcloud compute disks delete erdos831-order-replay-20261207 --zone=us-central1-c --project=plexus-168819 --quiet
gcloud compute instances list --project=plexus-168819 --filter='name=erdos831-h6-replay-20261207' --format='value(name)'
gcloud compute disks list --project=plexus-168819 --filter='name=erdos831-order-replay-20261207' --format='value(name)'
```

The bucket-writer identity was created only for this job. After deleting the dedicated VM, retire its writer access while keeping the checkpoint bucket readable by the project maintainers.

```sh
gcloud storage buckets remove-iam-policy-binding gs://plexus-168819-erdos831-h6 --member=serviceAccount:erdos831-h6-replay@plexus-168819.iam.gserviceaccount.com --role=roles/storage.objectAdmin
gcloud iam service-accounts delete erdos831-h6-replay@plexus-168819.iam.gserviceaccount.com --project=plexus-168819 --quiet
```

Handoff verified at 21:10 UTC on December 7. The shared machine was preempted after 724 unique exclusions. The dedicated machine imported a saved theorem and printed the three standard axioms, started 44 Lean workers under its boot-enabled systemd unit, and advanced the disk receipt count to 729 unique kernel-checked exclusions with zero unresolved failures. GCS already held 45 complete shards. The shared machine is TERMINATED. The temporary runtime staging disk was detached, deleted and its filtered listing returned empty. The dedicated VM and proof disk remain allocated for the handoff.

## Six-point equality complete (2026-12-07)

The cloud replay kernel-checked all 2,330 archived exclusions (146 shards, 0 failures; finished 21:39 UTC). The assembly checked every source hash, compiled the 146 group proofs and the equality, then imported the final module in a fresh Lean process:

```
'Erdos831.lower_six' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos831.h_six' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The 2,330 generated sources are in Replay/SixReplay/ (about 293 MB). On the Hive Mac their SHA-256 hashes were re-checked against the replay transcript: 2,330 match, 0 mismatch, 0 missing. No sorry, native_decide or new axiom occurs. Build route: `cd Replay && lake exe cache get && LEAN_NUM_THREADS=8 lake build SixReplay` on a large build host. The replay VM and its proof disk were deleted after collection; the checkpoint bucket keeps the receipts. The seven-point lower bound has not been started.

## Seven-point pilot (2026-12-07)

Lean checked 200 sampled mask exclusions, all 39 branches of 20 sampled full-system words, 40 local sign-coverage probes and two conditional Gram contradictions. A 32-seed profile makes exhaustive prefix certification the dominant cost. The direct traversal scenario is $7,000–$46,000 in spot compute. The recommendation is to require one complete seed certificate with shared subproofs before funding a full run. Measurements, assumptions and remaining geometry obligations are in [H7_PILOT.md](H7_PILOT.md).
