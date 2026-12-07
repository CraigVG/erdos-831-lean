# Six- and seven-point lower bounds

## Six points

The first geometric reduction has to prove three restrictions on five-point deletions beyond the common-chord rule. The implementation uses the four-circle multiplicity bound of Harborth and Mengersen, completion of the equal-radius orthocentric quadruple, and the parallelogram constraint. The manuscript then allows 99 patterns in 24 possible strict radius orders. The archived solver transcripts are rows of the form `{word,order,result}`. Of the 2,376 rows, 2,330 are infeasible, leaving 46.

A kernel proof needs a realization of the angle and distance constraints for every geometric configuration. The constraints include signed Grassmann–Plücker identities, the acute/supplement angle choice, circular order at a vertex and strict differences between two arcsines. Certificate extraction for each infeasible system needs both the Boolean case proof and rational linear-arithmetic witnesses. A second solver returning the same status does not provide those proof terms.

The finite join is an independent, smaller target. Vertex permutations of 46 ordered rows give 4,140 labelled words. The published join tests 125,820 compatible pairs and uses a 256-bit mask for the four unassigned triples. A smaller equivalent search fixes the first five vertices to one of the 46 rows up to permutation. Conditional exclusion can then be checked on the actual allowed lists, with the 46-order geometric premise visible in the theorem statement.

## Seven points

The source enumerates 22,735,654 six-vertex prefixes and 2,578,120 full words. Sign compatibility reduces these to 105,213. Fixed-sign comparisons remove 104,364, and the full relaxation excludes 842 of the remaining 849. Seven final algebraic cases remain. There are also 442 order-coverage queries and 45,453 five-point sign lists to justify. The compressed evidence records masks, identifiers and decisions. A proof must establish completeness of the masks before using any infeasibility result for a fixed mask.

The linear part can in principle use a proof-producing solver to propose rational Farkas multipliers and Boolean resolution clauses. Lean must check the multipliers against exactly the generated constraints and check that the final empty clause follows. The last seven cases require separate polynomial or direction certificates. The five-point development provides machinery for signed direction equations but does not establish completeness of any seven-point search.

## Resource forecast before the pilots

The 59,049-word five-point coverage check took about five minutes and used roughly 16 GiB near the end of one cloud build. The six-point join has only ten local digits per deletion and can be partitioned by one fixed first deletion. A provisional target for an optimized, sharded check is 5–60 minutes and under 16 GiB per shard. The full geometric and arithmetic six-point proof has no measured end-to-end runtime yet.

At one to ten seconds of Lean checking per fixed-sign exclusion, the 104,364 seven-point exclusions alone would cost about 29–290 single-core hours, before proof generation, combinatorial coverage or the other queries. At 16 simultaneous jobs this is 1.8–18.2 hours under ideal scheduling. With a 110 GiB VM and 16 workers, each worker must fit below approximately 6 GiB including overhead. These are planning scenarios. Solver verdict timing cannot establish kernel checking time. If proof size or a missing Lean proof rule prevents replay of a representative query, establish that bottleneck before scaling the solver workflow.

Source: preprint v1.0.1, sections 4–5, and the verification bundle's six-seven/certificate.py, join.py, five.py, signs.py and evidence/. The cloud ceiling for this task is $40.

## First measured results

The conditional six-point join passed a cloud kernel build in 63.03 s. GNU time reported 8,862,768 KiB maximum RSS (8.45 GiB). The input is the 46 ordered rows retained in the primary cvc5 transcript. Lean checks the projected masks against their vertex permutations and exhausts the ten new ranks after fixing the first deletion up to relabelling. This is a check of the join conditional on the local-order list.

Five evenly spaced entries in the sorted list of 2,330 exclusions were tested. With cvc5 1.0.3, two runs returned `unsat` then terminated without a proof. Three returned 315,523–584,242 bytes of Alethe text containing undefined proof steps. With cvc5 1.4.2, the same five queries all emitted proofs (103,955–2,300,443 bytes) without the rule names `undefined`, `hole` or `trust` in the sampled text. The newer output is evidence for investigating proof reconstruction, not a Lean theorem. Input translation and geometric soundness are separate obligations.

## Lean reconstruction pilot

Lean-SMT revision 128ec3262463d18cf78931a4f5dd4adf4a9e489c, built against this project's Lean and Mathlib, reconstructed all five sampled exclusions. The driver was scripts/lra_lean_pilot.py with the verification bundle's angles.py and signs.py. These theorems take the translated linear constraints as hypotheses. All five axiom reports contain exactly propext, Classical.choice and Quot.sound.

| Word | Order | Seconds | Maximum RSS (KiB) |
|---|---|---:|---:|
| 0010120213 | 0123 | 23.76 | 5255484 |
| 0011021313 | 3102 | 17.45 | 4682864 |
| 0011121232 | 2301 | 20.59 | 4794712 |
| 0011123230 | 1032 | 18.99 | 4707692 |
| 0012333220 | 3210 | 44.33 | 6416360 |

At these rates, checking 2,330 cases sequentially would take 11–29 hours. Seven-point sign queries differ in shape and size, so these measurements cannot establish their runtime. Scaling the five-point pilot alone cannot prove the bound. The missing implication includes the 2/3 circuit sign split for lifted points, incircle sign comparisons, normalized angle addition on every pencil, and strict ordering of differences of inverse-sine angles. The geometric filters used before the solver also need proofs. An alternative prototype retaining unordered local direction constraints left 60 five-point types and 67,415 six-point extensions after testing every deletion.

## Measured estimate at the dedicated-VM handoff

The first 724 unique, unconditional six-point replay cases used a median 22.315 seconds per Lean worker, a 95th percentile of 33.685 seconds and peak RSS of 5,749,976 KiB. The measured sum was 16,942.48 worker-seconds. All 2,330 geometry bridges and the conditional six-point classification had already passed separately.

For seven points, the independent archive records 160,285 infeasible fixed-sign masks across 104,364 words. Its cvc5 decision pass took 699.44 seconds on 52 workers. Applying the measured six-point median to those masks gives about 994 worker-hours, or 22.6 hours at ideal 44-worker utilization. This estimate covers only that replay pass. Query shapes differ, and the cost of sign completeness, the 22,735,654 six-prefix enumeration, the 842 full-system exclusions, and the seven terminal algebraic cases has not been measured in Lean. No seven-point lower-bound replay was started.
