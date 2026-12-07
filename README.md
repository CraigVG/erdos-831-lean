# Erdős problem 831: five points and two larger witnesses

Five points in the Euclidean plane with no three collinear and no four concyclic determine at least four distinct circumradii. An explicit configuration attains four. Six- and seven-point configurations attain five and eight, respectively. The matching lower bounds for six and seven points remain open in this formalization.

| Result | Lean declaration |
|---|---|
| h(5) = 4 | Erdos831.h_five |
| 4 ≤ h(5) | Erdos831.lower_five |
| h(5) ≤ 4 | Erdos831.Five.upper_five |
| h(6) ≤ 5 | Erdos831.Six.upper_six |
| h(7) ≤ 8 | Erdos831.Seven.upper_seven |

The three witness cardinalities are proved by the declarations named `exact_count` in the Five, Six and Seven namespaces. The five-point lower bound includes the exceptional real case. See [STATUS.md](STATUS.md) for intermediate theorems and [FEASIBILITY.md](FEASIBILITY.md) for the remaining lower bounds.

## Build and inspect

Install elan, clone the repository, and run the following commands from its root. The toolchain file selects Lean 4.35.0 and Lake pins Mathlib to 56a005855ea17e0b0958f73ec801ae140b0a1679. The generated certificates are committed. No solver is needed for this build.

```sh
lake exe cache get
lake build
lake env lean --stdin <<'LEAN'
import Erdos831.LowerFive
import Erdos831.Six
import Erdos831.Seven
#print axioms Erdos831.h_five
#print axioms Erdos831.lower_five
#print axioms Erdos831.Five.upper_five
#print axioms Erdos831.Six.upper_six
#print axioms Erdos831.Seven.upper_seven
LEAN
```

```text
'Erdos831.h_five' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos831.lower_five' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos831.Five.upper_five' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos831.Six.upper_six' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos831.Seven.upper_seven' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Palomar comparison

The root-level [Challenge](Challenge.lean) fixes every definition, imports only Mathlib, and leaves the five-point assertion as the single challenge hole. [Solution](Solution.lean) proves the same assertion. The Comparator configuration selects `Erdos831.Palomar.h_five` and has an empty definition list because every definition in the statement has its value specified. The human maintainer and the AI roles are recorded in [formalization.yaml](formalization.yaml).

## Sources and authorship

Erdos831.lean excerpts the problem and supporting definitions from the Formal Conjectures Authors' Apache-2.0 development. The source revision and license notice are retained in the file. This project is licensed under [Apache-2.0](LICENSE). [Upstream problem statement](https://github.com/google-deepmind/formal-conjectures/blob/599cfdfc8758de33186b134b3da34563305b7e9c/FormalConjectures/ErdosProblems/831.lean) · [Preprint and verification bundle](https://doi.org/10.5281/zenodo.24939293)

The Lean code was written by AI models (OpenAI Codex, coordinated by Anthropic Claude). Craig Vander Galien did not write or check the mathematics himself; correctness rests on the Lean kernel check.
