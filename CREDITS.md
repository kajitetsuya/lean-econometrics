# Credits

Tetsuya Kaji initiated and directs this project. AI agents assisted with Lean implementation, documentation, and verification. The Lean kernel checks the formal proofs. Interpreting a result still requires reading its statement, including its assumptions.

The library builds on [Lean](https://github.com/leanprover/lean4) and [Mathlib](https://github.com/leanprover-community/mathlib4). Lake resolves the dependency revisions in `lake-manifest.json`. Dependency sources and compiled artifacts are excluded from the distribution.

The mathematical sources are credited in individual modules where available. Some results are local derivations or specializations. The profile estimation arguments draw on work on adversarial estimation by Tetsuya Kaji, Elena Manresa, and Guillaume Pouliot. See also [An Adversarial Approach to Structural Estimation](https://doi.org/10.3982/ECTA18707). The profile bounds in this library are deterministic comparisons and consistency arguments.

For attribution of this software, see [CITATION.cff](CITATION.cff). When citing a specific result, please identify the module, theorem, and source revision used.

The Lean source is distributed under [Apache-2.0](LICENSE). The cited publications and external dependencies retain their respective terms.
