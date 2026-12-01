# Quantum entropies violate classical entropy inequalities without entanglement

A compact manuscript on an entropy inequality that holds for every classical distribution and fails for fully separable states of five qubits.

The example refutes the Cadney–Linden–Winter conjecture that all balanced classical entropy inequalities hold for von Neumann entropy, even when restricted to fully separable states. It also answers negatively Winter's later proposal that the classical and fully separable entropy cones coincide. Kaced's five-variable classical counterexample and local Fourier measurements already separate the two cones on six parties. The conditioned Zhang–Yeung inequality separates them on five.

| Document | PDF | LaTeX source |
|---|---|---|
| Main paper | [Quantum entropies violate classical entropy inequalities without entanglement](paper/conditional_zhang_yeung.pdf) | [paper/main.tex](paper/main.tex) |
| Companion | [Additional constructions](paper/additional_constructions.pdf) | [notes/extended_results/main.tex](notes/extended_results/main.tex) |

## The manuscript

1. Section 1 states the conditioned Zhang–Yeung inequality and its violation without entanglement.
2. Section 2 locates the separation between the classical and fully separable entropy cones and discusses the open four-party case.
3. Section 3 proves that a mixture of six product states gives
   $\mathcal Z_Q=\varepsilon^2\ln(\varepsilon^2)/21+O(\varepsilon^2)<0$.
4. Section 4 gives a twelve-atom classical law violating the formal dual of Zhang–Yeung, turns it into quantum counterexamples by purification and Fourier measurement, and applies the construction to Kaced’s five-variable example.

Appendix A proves that fermionic Gaussian states satisfy every balanced classical entropy inequality when the parties are groups of modes.

The conditioned inequality is classically valid because one can apply Zhang–Yeung to each conditional distribution and average. Formal duality is a separate operation: it preserves Shannon-type inequalities, but does not preserve arbitrary classical inequalities. Failure of the formal dual supplies the purification construction.

The principal source for the exposition and analytic example is the supplied 33-page *research note*, especially §2.3. [Source provenance](notes/source_provenance.json) records the two supplied PDFs, their hashes, and the relevant sections.

## Additional constructions

The [companion](paper/additional_constructions.pdf) gives the state preparations and proofs for the following examples.

- A ten-atom classical dual witness and its pure and fully separable Fourier realizations. A finite type class gives a pure state with flat marginal spectra and a one-dimensional invariant space.
- A rational seven-product-state witness on five qubits, its full-rank perturbation, and a sparse pure-state family with a five-dimensional memory.
- A dephasing construction with four independent classical bits and a four-dimensional memory. A related family rules out any fixed multiple of the three-conditional-mutual-information correction to Ingleton. The companion also gives the commuting conditional expectations and a construction of constant-trace matrix inputs on uniform coordinates.
- A full-rank five-qubit family giving the sharp threshold $\beta=9/2$ for a weakened inequality and ruling out a fixed robust common-part correction.

## Reproduce the calculations

Python 3 and SymPy 1.14.0 suffice:

```sh
python3 -m venv .venv
source .venv/bin/activate
python -m pip install -r requirements.txt
python code/run_all.py
```

The [validation record](certificates/validation.json) covers nine checks for the paper and companion.

| Calculation | Program | Certificate |
|---|---|---|
| Six-state variance table and classical equality point | [certify_six_branch.py](code/certify_six_branch.py) | [six_branch.json](certificates/six_branch.json) |
| Twelve-atom dual family and exact integer comparisons | [certify_dual_family.py](code/certify_dual_family.py) | [dual_family.json](certificates/dual_family.json) |
| Ten-atom classical dual witness | [certify_classical_dual.py](code/certify_classical_dual.py) | [classical_dual.json](certificates/classical_dual.json) |
| Type class with flat marginal spectra | [certify_type_class.py](code/certify_type_class.py) | [type_class.json](certificates/type_class.json) |
| Rational five-qubit state and full-rank perturbation | [certify_five_qubit.py](code/certify_five_qubit.py) | [five_qubit.json](certificates/five_qubit.json) |
| Sparse pure-state family | [certify_pure_family.py](code/certify_pure_family.py) | [pure_family.json](certificates/pure_family.json) |
| Independent classical bits and dephasing | [certify_dephasing.py](code/certify_dephasing.py) | [dephasing.json](certificates/dephasing.json) |
| Full-rank example near the sharp threshold | [certify_sharp_threshold.py](code/certify_sharp_threshold.py) | [sharp_threshold.json](certificates/sharp_threshold.json) |
| Functional identities and duality conventions | [check_identities.py](code/check_identities.py) | [identities.json](certificates/identities.json) |

Each program accepts `--output FILE` or `--output -`. Natural-log and base-two quantities are labelled explicitly. The paper and companion prove the parameter-uniform claims analytically. The scripts verify the finite algebra and sign certificates.

## Build the PDFs

With `latexmk` and `pdflatex` installed, run either target from the repository root.

```sh
make paper
make companion
```

The outputs are `paper/conditional_zhang_yeung.pdf` and `paper/additional_constructions.pdf`, respectively.

## Lean proofs

The [Lean formalization](lean/README.md) uses Lean-QIT's density matrices, partial traces, and spectral von Neumann entropy. Its main theorem proves existence of a fully separable five-qubit state with negative conditioned Zhang–Yeung functional. The entropy limit is derived from the concrete marginal matrices, rather than assumed.

Run `cd lean && lake build --wfail` after fetching the pinned dependencies and mathlib cache. `lake env lean Audit.lean` reports the main theorem's axiom dependencies. GitHub Actions runs both commands. The scope of the formal proof and the parts of the paper outside it are listed in the Lean project documentation.
