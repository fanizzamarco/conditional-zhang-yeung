# Lean formalization

The project uses Lean 4.24.0 and mathlib v4.24.0, with dependency revisions pinned in `lake-manifest.json`.

```sh
cd lean
lake exe cache get
lake build --wfail
```

## Checked statements

- `ConditionalZhangYeung/SixBranch.lean` defines the six actual branches, their rational probabilities and tangents. It computes all eleven marginal weighted variances, proves their signed sum is `-1/21`, and checks both classical conditional-independence identities and normalization. These finite computations use kernel reduction through `decide`.
- `ConditionalZhangYeung/Algebra.lean` proves the CMI expansion, cancellation of a common conditioning entropy, balance under modular shifts, and the algebraic purification identity under an explicit complement-entropy premise.
- `ConditionalZhangYeung/Asymptotic.lean` proves that the logarithmic leading term dominates a quadratically bounded remainder. It gives the explicit cutoff `exp (-(21*C+1)/2)` and proves existence of an interval of negativity from a local remainder bound.

## Connection to the paper

The finite calculation verifies the coefficient in Section 3 directly from the state data. The scalar theorem verifies the last implication of that proof. The intervening spectral argument establishing the von Neumann entropy expansion is proved in the manuscript and remains to be formalized. Density matrices, separability, the classical Zhang–Yeung theorem, and Fourier measurement are not defined in this Lean project. In particular, the Lean library does not claim an end-to-end formal proof of the quantum counterexample.

There are no admitted proofs or project-specific axioms. Standard logical foundations inherited from Lean/mathlib are reported by `#print axioms` when auditing the declarations.

Run `lake env lean Audit.lean` to print the dependencies of all fourteen proof declarations. The checked declarations depend only on the standard `propext`, `Classical.choice`, and `Quot.sound` foundations; none depends on an admitted-proof axiom.
