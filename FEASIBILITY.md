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
