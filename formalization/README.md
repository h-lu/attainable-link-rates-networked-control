# Lean formalization

**18/18 main targets proved.** The Lean development proves all 18 frozen targets across Theorems A–G, covering exact membership complexity, simultaneous realization, non-Borel sections, window lower bounds, graph restrictions, cumulative excess, and joint convex targets.

The archived proof source was independently checked locally with Lean checker, Con-Ron and NanoDa. The target declarations depend on the three standard axioms `propext`, `Quot.sound` and `Classical.choice`. The statement and solution files use matching declaration names and types. The public CI runs the pinned, sandboxed Palomar mechanical verification workflow on the configurations listed below.

## Target declarations

- `Attainable.theorem_A` — `RateReview.A.Solution`
- `Attainable.theorem_B_closure` — `RateReview.B.Solution`
- `Attainable.theorem_B` — `RateReview.B.Solution`
- `Attainable.theorem_B_boundary` — `RateReview.B.Solution`
- `Attainable.theorem_C` — `RateReview.C.Solution`
- `Attainable.theorem_D1` — `RateReview.D.Solution`
- `Attainable.theorem_D2` — `RateReview.D.Solution`
- `Attainable.theorem_D3` — `RateReview.D.Solution`
- `Attainable.theorem_E` — `RateReview.E.Solution`
- `Attainable.theorem_F1` — `RateReview.F.Solution`
- `Attainable.theorem_F2` — `RateReview.F.Solution`
- `Attainable.theorem_F3` — `RateReview.F.Solution`
- `Attainable.theorem_G1_range` — `RateReview.G.Solution`
- `Attainable.theorem_G2_G4_range` — `RateReview.G.Solution`
- `Attainable.theorem_G1_graph` — `RateReview.G.Solution`
- `Attainable.theorem_G2_G3_G4_graph` — `RateReview.G.Solution`
- `Attainable.theorem_G1_burst` — `RateReview.G.Solution`
- `Attainable.theorem_G5` — `RateReview.G.Solution`

## Reproduce

Install Elan and use the pinned versions in `lean-toolchain` and `lake-manifest.json`.

```sh
cd formalization
sha256sum -c PROOF-SOURCES.sha256
lake exe cache get
lake --no-cache comparator --config RateReview/A/comparator.json
lake --no-cache comparator --config RateReview/B/comparator.json
lake --no-cache comparator --config RateReview/C/comparator.json
lake --no-cache comparator --config RateReview/D/comparator.json
lake --no-cache comparator --config RateReview/E/comparator.json
lake --no-cache comparator --config RateReview/F/comparator.json
lake --no-cache comparator --config RateReview/G/comparator.json
```

The [source checksums](PROOF-SOURCES.sha256) identify the exact mathematical sources and Comparator configurations. The [metadata](formalization.yaml) records the paper and formalization scope. The original Lean project is licensed under [Apache-2.0](LICENSE); third-party code retains its original notices.
