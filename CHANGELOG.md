# Changes

## 0.2.0 (2026-12-23)

- Moves to Lean 4.37.1 and Mathlib [58f6e1a](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf) (tag `v4.37.1`). Mathlib is still the only direct dependency.
- Renames the example modules from `Examples` to `EconometricsExamples`, so that they no longer clash with the `Examples` library in [EmpiricalProcess](https://github.com/kajitetsuya/lean-empirical-process). For example, `import Examples.GMM` becomes `import EconometricsExamples.GMM`. The declarations inside keep their names.
- No declaration in the source was removed or renamed, and no theorem gained an assumption. Some statements are elaborated through renamed Mathlib constants, such as the Fourier characters now under `AddCircle`. A downstream proof that unfolds such a term can need a small change.
- Four index lemmas no longer depend on the axiom `Quot.sound`.
- Projects on Lean 4.35.0 can stay on commit `ff140bc`.

## 0.1.0

The first public version, on Lean 4.35.0 (commit `ff140bc`).
