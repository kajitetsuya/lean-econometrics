# Econometrics in Lean

A Lean 4 library for proving what a model identifies, how an estimator behaves under a sampling law, and when a confidence set covers its target. [Mathlib](https://github.com/leanprover-community/mathlib4) is the only direct dependency.

## Start with identification

Suppose the observation is the sum of two numbers. If the sum is one, their average must be one half. Their first coordinate can be zero or one, as the pairs (0, 1) and (1, 0) show. The [quickstart](Quickstart.lean) proves both statements and checks that an impossible observation does not imply point identification.

With [elan](https://lean-lang.org/install/) and Git installed, open a terminal in the directory containing `lakefile.toml`. For the small example, run

```sh
lake build Econometrics.Identification.IdentifiedSet
lake env lean Quickstart.lean
```

The first build fetches dependencies. On a fresh standalone checkout, `lake exe cache get` can download Mathlib build artifacts before building. The pinned versions are Lean 4.37.1 and [Mathlib 58f6e1a](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf).

For the full library and examples, run

```sh
lake build
lake env lean Workflows/LinearIdentification.lean
```

The workflow succeeds silently. The build itself includes diagnostic output from the examples. In another Lean project, import a specific module to keep dependencies small or use `import Econometrics` for the library. The following imports suffice for the basic identified set and its linear specialization.

```lean
import Econometrics.Identification.LinearMoments

open Econometrics.Identification

#check identifiedSet
#check PointIdentified
#check pointIdentified_linearMap_iff_ker_le
```

## Worked proofs

Each file below is a standalone client. After the full build, use `lake env lean` followed by its path.

| Question | Where to start |
|---|---|
| Which linear contrasts are identified if the whole coefficient vector is not? | [Linear moments](Workflows/LinearIdentification.lean) |
| Can the same randomized trial identify one target and only bound another? | [Binary encouragement](Workflows/BinaryEncouragement.lean) |
| Why does imputing missing outcomes require a sharp null? | [Randomization inference](Workflows/Randomization.lean) |
| How does a fitted weight enter a two-step confidence interval? | [Two-step GMM](Workflows/TwoStepGMM.lean) |
| Can two attainable target values arise from the same model? | [Joint identification](Workflows/JointIdentification.lean) |
| What changes when the response regression is learned? | [Adjusted means](Workflows/LearnedAdjustment.lean) |
| When do individual and cluster weights change the target? | [Unequal clusters](Workflows/ClusterWeighting.lean) |
| What remains valid when take-up vanishes? | [Weak instruments](Workflows/WeakInstruments.lean) |
| How can dependent forecasts be compared at a tie? | [Forecast comparison](Workflows/ForecastComparison.lean) |
| How can sequential elimination protect all welfare-maximizing policies? | [Policy choice](Workflows/PolicyChoice.lean) |

## Explore the library

The [module index](docs/Modules.md) links every library module and example. The [guide to assumptions](docs/Scope.md) distinguishes general theorems from worked models. See also the [changes](CHANGELOG.md), [credits](CREDITS.md), and [citation metadata](CITATION.cff).

This is an independent research library. Selected definitions and results are candidates for discussion on the [MathEconLib econometrics roadmap](https://github.com/matheconlib/matheconlib/issues/914). MathEconLib is not a dependency. The interfaces may change as applications develop.

## Verify

Run `python scripts/verify.py` with Python 3.10 or later to build the project, check each workflow separately, and audit the axiom dependencies of compiled declarations. For an unmodified source distribution, add `--checksums` to verify the supplied SHA-256 manifest before building. The manifest covers the distributed source files, excluding itself.

## License

Copyright 2026 Tetsuya Kaji. Distributed under the [Apache License 2.0](LICENSE).
