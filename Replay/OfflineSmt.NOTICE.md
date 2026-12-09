# Offline six-point arithmetic proof replay

This project contains a solver-independent subset of [Lean-SMT](https://github.com/ufmg-smite/lean-smt/tree/8e85c2e25b0f2b67aa0afc8f8896a1f28069accd) at commit `8e85c2e25b0f2b67aa0afc8f8896a1f28069accd`. The proof-rule lemmas and most rule reconstruction code in `Smt/` retain their upstream copyright headers and are distributed under the Apache License 2.0 in the repository root. The enum names/order used in `FrozenCvc5/Enums.lean` and `scripts/offline_enums.json` are adapted from [lean-cvc5](https://github.com/abdoo8080/lean-cvc5/tree/d19a134c237ec7f0cb86c2027062eedeb577a9a9) at `d19a134c237ec7f0cb86c2027062eedeb577a9a9`, also Apache-2.0. The accompanying `OfflineSmt.AUTHORS.txt` reproduces the upstream attribution lists. Copyright remains with the authors listed in the source files and their affiliated institutions.

## Modifications

- `FrozenCvc5.lean` is a data-only representation of finite term/proof DAGs. It has no native bindings, solver, process invocation, or file I/O.
- `Smt/Reconstruct.lean` retains the rule reconstruction and cache interfaces, removes solver integration and trusted/unfinished-step fallbacks, and fails on unsupported rules. The copied real-arithmetic and Boolean reconstructors omit unused transcendentals and all native reduction paths. The equality-only sum-of-upper-bounds repair from the original six-point replay is incorporated in `Smt/Reconstruct/Real.lean`.
- `SixReplay/OfflineCertificate.lean` decodes the proof data embedded in each case, proves the correspondence between its hypotheses and the retained original geometry assertions using definitional equality and proof-producing simplification, reconstructs the entailment, and assigns a proof of `False`. Lean checks the result; no solver verdict, certificate rule, or input mapping is taken as an axiom.
- Each ordered case retains the original geometry proof for every assertion actually used by its certificate. The other assertions are not needed for the contradiction. The case theorem still proves the same `Excluded` predicate from the same `Frame.Hits` hypotheses. The final coverage theorem, assembly, Challenge, and Solution statement are unchanged.

## Reproduction

For checking the submission, only the pinned Lean/Mathlib workspace is required. After materializing the manifest's Git dependencies and trusted Mathlib cache, `cd Replay && lake build Challenge Solution` does not run a solver or download anything. All certificate bytes are hexadecimal string literals in the case source files, so they are covered by Lake's source hashing and are included in the checked-out source size.

To regenerate the data (not required to build or verify), use Python with `cvc5==1.3.2` and `z3-solver==4.15.4.0`, and the original indexed case sources at commit `45f545782db3e7bc333571295193719df79e6909`. From the repository root run:

```sh
python scripts/generate_offline_certificates.py --base 45f545782db3e7bc333571295193719df79e6909 --workers 1
```

The script prints one JSON receipt per case, including selected hypothesis count, term/proof node counts and encoded sizes. It invokes the solver only during generation. The emitted Lean proof is separately checked against the actual geometry statement, irrespective of what the solver says.

### Data format 83101

Each hexadecimal string sequence decodes to unsigned base-128 varints and length-prefixed UTF-8 strings. Header: format `83101`, term count, proof count. Each term has pinned kind/sort codes, a list of backwards child references, and (where applicable) symbol, Boolean, signed integer/rational or skolem data. Each proof has a rule code, result term index, argument term indices, backwards child-proof references and a rewrite code when applicable. A final list of term indices describes the supplied hypotheses in Lean binder order. The last proof is the proof of `False`. Signed integers use zigzag encoding. The parser checks counts, references, version and exact end of input; unsupported proof rules fail elaboration. The terms and proof rules are not compiled Lean or native artifacts.
