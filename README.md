# Erdős problem 831: five- and six-point equalities

Five points in the Euclidean plane with no three collinear and no four concyclic determine at least four distinct circumradii. An explicit configuration attains four. Six points in general position determine at least five distinct circumradii, and a configuration attains five. A seven-point configuration attains eight; the matching seven-point lower bound remains open in this formalization.

| Result | Lean declaration |
|---|---|
| h(5) = 4 | Erdos831.h_five |
| 4 ≤ h(5) | Erdos831.lower_five |
| h(5) ≤ 4 | Erdos831.Five.upper_five |
| h(6) = 5 | Erdos831.h_six |
| 5 ≤ h(6) | Erdos831.lower_six |
| h(6) ≤ 5 | Erdos831.Six.upper_six |
| h(7) ≤ 8 | Erdos831.Seven.upper_seven |

The three witness cardinalities are proved by the declarations named `exact_count` in the Five, Six and Seven namespaces. The five-point lower bound includes the exceptional real case. See [STATUS.md](STATUS.md) for intermediate theorems and [FEASIBILITY.md](FEASIBILITY.md) for the remaining lower bounds.

## Build and inspect

Install elan, clone the repository, and run the following commands from its root. The toolchain file selects Lean 4.35.0 and Lake pins Mathlib to 56a005855ea17e0b0958f73ec801ae140b0a1679. The root project builds the five-point result, witnesses, and six-point geometric classification. The full six-point replay is a separate nested Lake project. It includes pure-Lean replay of the stored ordered-exclusion certificates.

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

## Six-point Palomar comparison

The [Challenge](Replay/Challenge.lean) fixes the formal-conjectures definitions, imports only Mathlib, and leaves the six-point equality as its single challenge hole. [Solution](Replay/Solution.lean) imports the checked `SixReplay` assembly and proves the same equality. [Comparator](Replay/comparator.json) selects only `Erdos831.Palomar.h_six`. The maintainer and the AI roles are recorded in [formalization.yaml](Replay/formalization.yaml).

The nested project contains the 2,330 ordered exclusions as embedded finite proof certificates and their pure-Lean reconstruction. Its manifest uses only the pinned Mathlib dependencies and the contained geometry project. The original six-point kernel check reported only `propext`, `Classical.choice`, and `Quot.sound` for `Erdos831.h_six`. To rebuild on a sufficiently large Linux host:

```sh
cd Replay
lake exe cache get
lake build Challenge Solution
```

After pinned Git dependencies and the trusted Mathlib cache are materialized, the Challenge and Solution build needs no network or external solver. The source and regeneration format are described in [OfflineSmt.NOTICE.md](Replay/OfflineSmt.NOTICE.md). On Linux with bubblewrap installed, run `lake comparator --config comparator.json` in `Replay` to compare the two declarations. Palomar performs its own mechanical and editorial verification; a checked local build is not a registry entry.

## Sources and authorship

Erdos831.lean excerpts the problem and supporting definitions from the Formal Conjectures Authors' Apache-2.0 development. The source revision and license notice are retained in the file. This project is licensed under [Apache-2.0](LICENSE). [Upstream problem statement](https://github.com/google-deepmind/formal-conjectures/blob/599cfdfc8758de33186b134b3da34563305b7e9c/FormalConjectures/ErdosProblems/831.lean) · [Preprint and verification bundle](https://doi.org/10.5281/zenodo.24939293)

The Lean code was written by AI models (OpenAI Codex, coordinated by Anthropic Claude). Craig Vander Galien did not write or check the mathematics himself; correctness rests on the Lean kernel check.
