# The Zhang–Yeung inequality under quantum conditioning

Explicit counterexamples, analytic families, and exact certificates for the Zhang–Yeung functional when every entropy is conditioned on a common quantum memory.

Read the [paper](paper/conditional_zhang_yeung.pdf) or its [LaTeX source](paper/main.tex).

## The question

For four registers, use the balanced functional

$$
\mathcal Z(h)=3h(AB)+3h(AC)+3h(BC)+h(AD)+h(BD)-h(CD)
-4h(ABC)-h(ABD)-2h(A)-2h(B)-h(C).
$$

The classical Zhang–Yeung inequality is $\mathcal Z(H)\ge0$. Here the profile is

$$h_Q(X)=S(XQ)-S(Q),\qquad \mathcal Z_Q=\mathcal Z(h_Q).$$

“Conditional” means that the same quantum register $Q$ conditions every entropy. It does not mean that conditional-independence hypotheses are imposed. The results concern this shared-memory functional, rather than the unconditioned entropy profile of four disjoint quantum parties.

## Results

1. **A fully separable five-qubit counterexample.** Four classical bits and a qubit memory suffice. A seven-atom state with rational matrix entries has $\mathcal Z_Q\approx-8.8680431829720\times10^{-5}$ bits. An explicit full-rank, fully separable perturbation also violates the inequality.
2. **A sparse analytic pure-state family.** Local dimensions $(2,2,3,3,5)$ suffice. The marginal spectra are explicit, and an integer inequality proves negativity for every $a\ge2376$.
3. **An exact classical dual witness.** A ten-atom rational distribution violates the formal dual of Zhang–Yeung. Canonical purification gives $\mathcal Z_Q\approx-6.1558378686333\times10^{-5}$ bits; the sign reduces to comparing two integers.
4. **Flat spectra and invariant multiplicity one.** An exact type class gives a pure counterexample with every marginal spectrum flat. A finite-group construction realizes it using irreducible local representations with a one-dimensional invariant subspace.
5. **Independent classical coordinates.** Commuting dephasing maps give a counterexample with four independent classical bits and a four-dimensional memory, with $\mathcal Z_Q\approx-0.0122186515672671$ bits. The profile satisfies all classical Shannon inequalities.
6. **No finite Ingleton-defect repair.** For every finite $k$, the inequality $\operatorname{Ing}_Q+k\Delta_Q\ge0$ fails, where $\Delta_Q$ is the sum of the three conditional mutual informations on $A,B,C$.
7. **A sharp threshold.** With $t_Q=S(A\mid Q)+S(B\mid Q)+S(C\mid Q)-S(ABC\mid Q)$, the family $F_{\beta,Q}=\mathcal Z_Q+(\beta-4)t_Q$ is valid for all finite-dimensional quantum states **if and only if $\beta\ge9/2$**. Every smaller coefficient fails for a full-rank rational state of four classical bits and a qubit memory. The same family rules out the stated robust common-part correction.
8. **Matrix-entropy realization.** An explicit XOR construction converts any classical–quantum conditional profile with binary classical registers into constant-trace positive matrix inputs on independent uniform coordinates. The paper gives the exact conversion and its sign for balanced functionals.

## Why duality and purification are connected

Let $h(J)=S(A_J)_\sigma$ and let $\Psi_{A_NQ}$ purify $\sigma_{A_N}$. Purity gives

$$S(A_J\mid Q)_\Psi=h(N\setminus J)-h(N).$$

Polymatroid duality adds the modular term $\sum_{i\in J}h(i)$ to this expression. Every balanced functional annihilates that term, so

$$L\bigl(S(A_J\mid Q)_\Psi\bigr)=L^\perp(h).$$

For a classical law, locally measuring the purification in Fourier bases gives a stronger realization: the observed registers are independent and uniform, yet the equality still holds for every balanced functional. The paper proves this construction and tracks the total-entropy term explicitly.

[Kaced’s nonclosure theorem](https://doi.org/10.1109/TIT.2018.2823328) uses a classical violation of the dual of the five-variable MMRV inequality. Combined with the construction above, it implies that MMRV can fail under quantum conditioning, even with independent uniform classical registers. Kaced’s theorem supplies the classical input; the paper spells out the quantum consequence. The explicit witnesses here concern the particular four-variable Zhang–Yeung functional.

The discussion also distinguishes the general four-variable duality result of [Wu, Liu and Kang](https://doi.org/10.1109/ISNCC58260.2023.10323996) and the fixed-distribution separation between classical and quantum conditioning proved by [Beigi and Gohari](https://arxiv.org/abs/1207.3911).

## Reproduce the certificates

Python 3 and SymPy 1.14.0 are required. A virtual environment keeps the dependency local:

```sh
python3 -m venv .venv
source .venv/bin/activate
python -m pip install -r requirements.txt
python code/run_all.py
```

The command regenerates all seven checks and [the validation record](certificates/validation.json). The five-qubit and sharp-threshold programs use only the Python standard library; SymPy is used for the symbolic spectra and exact root isolation.

| Check | Program | Certificate |
|---|---|---|
| Functional identities and conventions | [check_identities.py](code/check_identities.py) | [identities.json](certificates/identities.json) |
| Ten-atom classical dual | [certify_classical_dual.py](code/certify_classical_dual.py) | [classical_dual.json](certificates/classical_dual.json) |
| Exact type class | [certify_type_class.py](code/certify_type_class.py) | [type_class.json](certificates/type_class.json) |
| Five qubits and full-rank perturbation | [certify_five_qubit.py](code/certify_five_qubit.py) | [five_qubit.json](certificates/five_qubit.json) |
| Symbolic pure family | [certify_pure_family.py](code/certify_pure_family.py) | [pure_family.json](certificates/pure_family.json) |
| Dephasing witness | [certify_dephasing.py](code/certify_dephasing.py) | [dephasing.json](certificates/dephasing.json) |
| Faithful qubit witness at $\beta=4.49$ | [certify_sharp_threshold.py](code/certify_sharp_threshold.py) | [sharp_threshold.json](certificates/sharp_threshold.json) |

Individual programs accept `--output FILE` or `--output -`. All use the same order `A,B,C,D` and label entropy units explicitly. The analytic proofs establish the full parameter ranges; the finite checks supply exact instances and symbolic identities.

## Build the paper

With `latexmk` and `pdflatex` installed:

```sh
make paper
```

The output is `paper/conditional_zhang_yeung.pdf`. The repository contains only the conditional results, their proofs, state data, and certificates.
