# Seven-point Lean feasibility pilot, 2026-12-07

**No-go for a direct replay.** The measured solver work looks affordable. The cost is in proving that the enumeration missed no word. A literal kernel traversal gives a planning range of **$7,000–$46,000 in spot compute**, with a central modeled subtotal of $16,925 before overhead. The range is conditional on obtaining the missing mathematical bridges. There is no measured upper bound on the cost of completing the theorem. Claim level **candidate** for the pilot measurements. `Erdos831.lower_seven` remains open in Lean.

## Solver and algebra results

Seed 83107. The draw was uniform without replacement over sorted mask IDs for stage one and sorted word IDs for stage two. Every mask of each selected stage-two word was included. Each proof ran in a fresh Lean 4.35.0 process using the pinned Lean-SMT plugin and the six-point equality-sum extension. Peak RSS is per process. A successful SMT receipt requires exit zero and exactly the three standard axioms. Z3 selected subsets of premises for the reduced queries. Lean reconstructed their contradictions independently.

| Task | Kernel result | Mean / median / p95 seconds | Maximum GiB | Projected worker-hours | Spot USD |
|---|---|---:|---:|---:|---:|
| Stage one, original constraints | 200/200 | 58.80 / 58.14 / 79.74 | 4.64 | 2,618 | 123.46 |
| Same 200 masks, reduced premises | 200/200 | 5.99 / 5.70 / 8.78 | 4.71 | 267 | 12.58 |
| Stage two, reduced premises | 20/20 words, 39/39 masks | 19.70 / 18.85 / 42.30 per mask | 6.78 | 9 | 0.42 |
| Five-point unlisted-sign contradictions | 40/40 pairs after retry | 33.55 / 30.10 / 49.14 on first attempts | 11.04 including retry | 452 | 21.32 |
| Global sign join | Exact sets for 12 surviving and 12 rejected words in 0.85 s | Batch | 0.75 | 25 | 1.20 |
| Two terminal Gram contradictions | Both Laurent determinant expansions and positivity contradictions checked | 6.57 and 7.84 per file | 1.87 | 0.004 for these two | <0.01 |

Raw and reduced stage one are alternative costs. For comparison, the latest valid receipt for each of the 2,330 six-point cases gives a median of 37.79 s. The earlier 22.315 s median covered the first 724. Original seven-point queries were slower in the large run. The first eight original queries under lighter concurrency took 35–39 s. The wall-time comparison includes changes in host load and theorem shape. The reduced seven-point queries prove contradictions among explicit hypotheses. The six-point production theorems also connect their hypotheses to geometry.

Stage-two extrapolation uses the **sum per sampled word**. The sign audit scales the first attempts plus one retry to 45,453 pairs. One first attempt hit the 120 s timeout and used 90.70 s on retry. The join sample includes 12 words absent from the survivor archive, drawn from the native seed slice. The kernel compared complete sets in both directions after transporting local masks outside Lean. The separate 70-bit lemmas prove that a compatible merge represents the intersection and that conflicting masks have no common extension. Their axiom reports contain only `propext` and `Quot.sound`.

The two algebra inputs are the archived Gram cases beginning `0011212232` and `0112211222`. Lean clears the positive denominators, checks the expanded three-by-three determinant, factors its numerator, and uses a strictly positive principal minor to exclude the remaining zero factor. The premises are the rank-two equation and principal-minor positivity in the archived monomial parametrization. Deriving them from a configuration still requires the hyperbola reduction and the exponent-matrix parametrization. The other five terminals include two log-convexity cases, one resultant/GCD case and two saturated ideal computations. Their replay costs remain unknown.

## Enumeration and cost model

A fixed-seed native profile ran **32 of 100,881** five-vertex seed orbits through the unchanged traversal rules. They reached 5,051 canonical six-prefixes, 210 final canonical words, and 54,363,479 visits before depth 35. The last count includes depth-20 canonicality candidates. Subtree sizes varied by more than three orders of magnitude. The 22,735,654 retained six-prefixes omit most of the internal work.

Lean separately checked four-digit subtrees from eight real words at each starting depth. The final block used three digits. Each transition tests the projected five-subsets against a specialized slice of the native master trie. The scalar version checked survivor counts. The packed version intersected tables and checked the exact surviving suffix bitmap. Both used kernel reduction. The table inputs still need a proof linking them to the audited local spectra.

| Starting depth | Scalar DFS, s for eight | Exact bitmap, s for eight | Scalar seconds per expanded node |
|---:|---:|---:|---:|
| 20 | 14.67 | 3.89 | 0.00833 |
| 24 | 2.20 | 1.40 | 0.00661 |
| 28 | 0.72 | 0.96 | 0.00766 |
| 32 | 0.39 | 0.91 | 0.01625 |

A separate kernel check tested all 49 final two-digit extensions on 12 prefixes against all 21 local restrictions in 0.54 s. At six vertices, 12 last-digit batches tested all seven colours and all 720 permutations in 23.74 s, including 6.04 s to load the permutation-table control. Using that marginal rate for 137,998,538 six-vertex candidates gives 8,077 worker-hours. Allowing seven times the rate for 18,053,847 seven-vertex candidates gives another 7,397 hours. These symmetry estimates depend on how early comparisons terminate.

The scalar estimate multiplies each profiled depth's expanded-node count by its measured band rate, uses the depth-20 rate below depth 20, and charges only canonical six-prefixes for their children. Resampling the 32 **whole seeds** 10,000 times gives 112,084–637,367 worker-hours for traversal alone, with a point estimate of 342,685. Adding symmetry, reduced masks, full systems, local signs, and the global join gives $6,051–$30,820. A 15–50% planning allowance for utilization losses, repeat work and assembly gives the headline range. Pricing assumes 40 occupied workers at $1.886208 per VM-hour. [Google Cloud Iowa N2 spot pricing](https://cloud.google.com/spot-vms/pricing?hl=en)

This is a sensitivity range for this implementation. Kernel timings came from prefixes known to extend, while native node counts came from random seed orbits. The cost of checking table provenance, initial order coverage, the unmeasured terminals, geometric bridges, disk storage at production scale, and proof engineering could move the total outside it. Reuse across subtrees could substantially reduce it. The small-sample bootstrap cannot capture seed classes absent from the draw.

## Recommended construction and decision gate

1. Prove that a putative seven-point configuration with at most seven radii yields a ranked word and compatible orientations. Reuse the six-point deletion bound, ranked-plane constraints, pencil-angle and bracket lemmas. Prove local order coverage for the five-point tables, including the archive's 442 order exclusions. Prove parity transport, both reflections and the unrestricted fallback for the 185 incomplete sign lists.
2. Give every trie transition a checked derivation from the local five-point table. Represent a search certificate as a directed acyclic graph of residual table states. A split covers every digit. A rejected edge identifies a forbidden local prefix or a verified lexicographically improving permutation. Identical states can share a theorem only after establishing equality of all remaining restrictions, including the symmetry and sign context. Use the packed suffix theorem for dense terminal blocks. Check the sign join against all 21 restrictions, admitting unrestricted signs when the archive falls back. A count or hash alone cannot justify coverage.
3. Generate geometry-indexed premises for each retained SMT core and prove that each indexed constraint holds. Bind every terminal leaf to its word and sign mask. Use the existing standard-axiom check on the assembled theorem. For the two non-transposition cases, export explicit ideal membership multipliers and check their polynomial identities and saturation hypotheses in Lean.
4. **Next gate:** take one whole seed containing a survivor from its verified local inputs through the Lean coverage theorem and one geometry-linked exclusion. Measure distinct reusable states, certificate bytes, and actual checking time. Stop the direct approach if state sharing fails to reduce the projected cost sufficiently for a separately approved budget, or if the certificate cannot establish complete coverage. The pilot authorizes no scale-up.

## Reproduction

The proof repository base was `6b3925369c998eecaae71b32d1acecc813ba2d37`. The archive was Discovery Lab direction 070, `note/verification`, in checkout `a5a732ec98e08a3bcc0fbfa57ddf30e1534b04f5`. The input digests are in `Pilot/receipts/inputs.sha256`. The sample IDs, per-process results and resource receipts are in `Pilot/receipts/`. The verified Lean slices are in `Pilot/`.

Run `python3 scripts/h7_estimate.py` from this repository to recalculate the model. It uses the six-point transcript described in STATUS.md. To regenerate the SMT probes in a scratch directory, run `h7_sample.py VERIFICATION` to make the sample JSON, put `VERIFICATION/independent` on PYTHONPATH and run `h7_queries.py SAMPLE.json` with Z3 4.8.12. Run `h7_local_signs.py oriented-certified.jsonl.gz` for the separate sign draw. Compile EqualitySum.lean as module EqualitySum in the pinned SMT environment. Invoke `h7_run.py PLUGIN` for reduced queries or pass a quoted file pattern for the original and sign queries. LEAN_NUM_THREADS was 1. GNU time reports elapsed seconds and maximum KiB per invocation. Each probe's hypotheses can be traced by assertion index to its archived builder.

`h7_seed_profile.py VERIFICATION` builds the ranked table and profiles only the selected seeds. In the same scratch directory run `h7_trie.py VERIFICATION SAMPLE.json` and `h7_join.py VERIFICATION SAMPLE.json`. The slice, fringe and terminal generators describe their archive inputs in their source. The pilot created one spot VM and one auto-delete boot disk. The deletion receipt and final project-wide filtered listings are retained.

**Pilot spend:** approximately **$0.49**, estimated from 15.46 minutes from VM creation through completed deletion at the listed spot rate, including a sub-cent allowance for the 100 GB standard disk and ephemeral IPv4 address. The final billed amount may differ. The instance and disk listings both returned `[]`.
