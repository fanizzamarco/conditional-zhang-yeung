# An entropy witness of quantumness without entanglement

A compact manuscript on an entropy inequality that holds for every classical distribution and fails for fully separable states of five qubits.

The example refutes the Cadney–Linden–Winter conjecture that all balanced classical entropy inequalities hold for von Neumann entropy, even when restricted to fully separable states. It also answers negatively Winter's later proposal that the classical and fully separable entropy cones coincide. The paper relates this explicit five-qubit construction to the larger counterexample implied by Kaced's earlier classical duality theorem.

Read the [paper](paper/conditional_zhang_yeung.pdf) or the [LaTeX source](paper/main.tex).

## The manuscript

The paper follows five steps:

1. State the conditioned Zhang–Yeung inequality and its violation without entanglement.
2. Place the result in the classical, separable, and quantum entropy-cone problems.
3. Prove the simplest example: six product states give
   $\mathcal Z_Q=\varepsilon^2\ln(\varepsilon^2)/21+O(\varepsilon^2)<0$.
4. Give a finite rational five-qubit witness, its full-rank perturbation, and a classical family with a negative formal dual.
5. Derive the purification and Fourier-measurement identities, explain when dual inequalities remain classically valid, and state the quantum consequence of Kaced’s classical theorem.

The conditioned inequality is classically valid because one can apply Zhang–Yeung to each conditional distribution and average. Formal duality is a separate operation: it preserves Shannon-type inequalities, but does not preserve arbitrary classical inequalities. Failure of the formal dual supplies the purification construction.

The principal source for the exposition and analytic example is the supplied 33-page *research note*, especially §2.3. [Source provenance](notes/source_provenance.json) records the two supplied PDFs, their hashes, and the relevant sections. The earlier extended manuscript sources remain in [notes/extended_results](notes/extended_results); they are not part of the compact paper.

## Reproduce the calculations

Python 3 and SymPy 1.14.0 suffice:

```sh
python3 -m venv .venv
source .venv/bin/activate
python -m pip install -r requirements.txt
python code/run_all.py
```

The [validation record](certificates/validation.json) covers nine checks. The compact manuscript uses these in particular:

| Calculation | Program | Certificate |
|---|---|---|
| Six-state variance table and classical equality point | [certify_six_branch.py](code/certify_six_branch.py) | [six_branch.json](certificates/six_branch.json) |
| Twelve-atom dual family and exact integer comparisons | [certify_dual_family.py](code/certify_dual_family.py) | [dual_family.json](certificates/dual_family.json) |
| Rational five-qubit state and full-rank perturbation | [certify_five_qubit.py](code/certify_five_qubit.py) | [five_qubit.json](certificates/five_qubit.json) |
| Functional identities and duality conventions | [check_identities.py](code/check_identities.py) | [identities.json](certificates/identities.json) |

The remaining checks support the extended results. Each program accepts `--output FILE` or `--output -`. Natural-log and base-two quantities are labelled explicitly. The paper proves the parameter-uniform claims analytically; the scripts verify the finite algebra and sign certificates.

## Build the paper

With `latexmk` and `pdflatex` installed:

```sh
make paper
```

The result is `paper/conditional_zhang_yeung.pdf`.

## Lean proofs

The [Lean formalization](lean/README.md) uses Lean-QIT's density matrices, partial traces, and spectral von Neumann entropy. Its main theorem proves existence of a fully separable five-qubit state with negative conditioned Zhang–Yeung functional. The entropy limit is derived from the concrete marginal matrices, rather than assumed.

Run `cd lean && lake build --wfail` after fetching the pinned dependencies and mathlib cache. `lake env lean Audit.lean` reports the main theorem's axiom dependencies. GitHub Actions runs both commands. The scope of the formal proof and the parts of the paper outside it are listed in the Lean project documentation.
