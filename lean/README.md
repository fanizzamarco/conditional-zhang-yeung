# Lean formalization

This project uses Lean 4.34.0, mathlib v4.34.0, and [Lean-QIT](https://github.com/QuAIR/Lean-QIT) at revision `8a931d4bda61ba503cfc0728704cfef5dedf2cff`. All dependency revisions are pinned in `lake-manifest.json`.

```sh
cd lean
lake exe cache get
lake build --wfail
lake env lean Audit.lean
```

## Main statement

`WitnessLimit.exists_fully_separable_five_qubit_violation` proves that there is a positive parameter for which the actual six-branch five-qubit density state is fully separable and has negative quantum-conditioned Zhang–Yeung functional.

The state is built with Lean-QIT's positive trace-one matrices and finite ensembles. Every subsystem entropy is the library's spectral von Neumann entropy of an actual partial trace. Full separability is expressed as a finite convex decomposition into products of five local density states, and proved with the six explicit branches.

The proof does not assume the entropy expansion. It establishes the limit of the natural-log functional divided by `t * log t`, for the state at parameter `sqrt t`, and proves that the limit is `1/21`. Since `t * log t` is negative near zero, this yields a violation.

## Proof structure

- `QuantumState.lean`: the actual five-qubit state, full separability, physical partial traces, and conditioned entropy functional.
- `QuantumBlockForm.lean`: the marginal matrices as explicit unnormalized two-by-two blocks; their trace, determinant, and spectral entropy.
- `QubitSpectrum.lean`: characteristic-polynomial roots and the bridge to Lean-QIT's von Neumann entropy.
- `EntropyLimit.lean`: the entropy contribution of a small eigenvalue, obtained from its determinant coefficient.
- `BlockAnalysis.lean`: the rank-one and strictly positive block cases.
- `QuantumCoefficients.lean`: the exact variance table and classification of the physical marginal blocks.
- `Baseline.lean`: exact cancellation of the entropy functional at the classical starting state.
- `WitnessLimit.lean`: the finite sums, the limit `1/21`, and the resulting fully separable counterexample.
- `SixBranch.lean` and `Algebra.lean`: the original rational data, classical independence checks, and entropy-functional identities.
- `Asymptotic.lean`: an auxiliary scalar remainder-bound theorem retained from the first version.

## Scope

The main quantum counterexample is formalized at the density-matrix and von Neumann entropy level. The formal proof uses a leading-ratio limit sufficient for negativity; it does not additionally state the manuscript's sharper `O(epsilon^2)` remainder estimate. The classical Zhang–Yeung theorem, the other examples, and the general Fourier/purification construction are not formalized here.

There are no admitted proofs or project-specific axioms. `Audit.lean` prints the axiom dependencies of the principal results, including the complete main theorem. GitHub Actions builds the pinned project and runs this audit.
