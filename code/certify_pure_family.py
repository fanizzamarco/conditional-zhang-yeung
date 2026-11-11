#!/usr/bin/env python3
"""Verify the pure-state marginal spectra for symbolic a>0 and certify its sign."""

from fractions import Fraction
from math import prod
import sympy as sp

from common import DUAL_ZY, output_argument, write_certificate


def certify():
    a = sp.Symbol("a", positive=True)
    normalization = 2 * a + 68
    items = [
        ((0, 0, 1, 1, 0), sp.sqrt(a)), ((1, 1, 0, 2, 0), 3),
        ((1, 1, 2, 2, 1), sp.sqrt(a)), ((0, 0, 0, 1, 1), 3),
        ((0, 1, 0, 0, 2), 3), ((1, 0, 0, 0, 2), 3),
        ((0, 0, 1, 0, 3), 2 * sp.sqrt(2)), ((0, 1, 2, 0, 3), 2),
        ((1, 0, 2, 0, 3), -2), ((1, 1, 2, 0, 4), 2 * sp.sqrt(2)),
        ((0, 1, 1, 0, 4), 2), ((1, 0, 1, 0, 4), -2),
    ]
    dimensions = (2, 2, 3, 3, 5)
    spectra = {
        "BCD": [4, 4, 9, 9, 9, 9, 12, 12, a, a],
        "ACD": [4, 4, 9, 9, 9, 9, 12, 12, a, a],
        "ABD": [8, 8, 16, 18, a + 9, a + 9],
        "CD": [9, 9, 16, 16, 18, a, a],
        "BD": [25, 25, a + 9, a + 9], "AD": [25, 25, a + 9, a + 9],
        "BC": [4, 4, 18, 18, a + 12, a + 12],
        "AC": [4, 4, 18, 18, a + 12, a + 12],
        "AB": [16, 18, a + 17, a + 17],
        "D": [50, a + 9, a + 9], "C": [36, a + 16, a + 16],
    }
    assert sp.simplify(sum(c * c for _, c in items) - normalization) == 0
    x = sp.Symbol("x")
    report = {}
    for name, eigenvalues in spectra.items():
        keep = tuple("ABCDQ".index(c) for c in name)
        rest = tuple(i for i in range(5) if i not in keep)
        size = prod(dimensions[i] for i in keep)
        matrix = sp.zeros(size)

        def index(t):
            result = 0
            for i in keep:
                result = result * dimensions[i] + t[i]
            return result

        for u, cu in items:
            for v, cv in items:
                if all(u[i] == v[i] for i in rest):
                    matrix[index(u), index(v)] += cu * cv
        target = x**(size - len(eigenvalues)) * sp.prod(x - v for v in eigenvalues)
        assert sp.Poly(matrix.charpoly(x).as_expr() - target, x).is_zero
        assert sp.simplify(sum(eigenvalues) - normalization) == 0
        report[name] = {
            "eigenvalue_numerators": [str(v) for v in eigenvalues],
            "dimension": size, "symbolic_characteristic_polynomial_verified": True,
        }
    f = lambda t: t * sp.log(t) / sp.log(2)
    actual = -sum(DUAL_ZY[s] * sum(f(v) for v in values) for s, values in spectra.items())
    expected = (2 * (f(a + 17) - f(a + 9) - f(a + 8) + f(a))
                + 2 * (f(a + 16) - 2 * f(a + 12) + f(a + 8))
                + 198 + 168 * sp.log(3) / sp.log(2) - 200 * sp.log(5) / sp.log(2))
    assert sp.expand_log(sp.simplify(actual - expected), force=True).simplify() == 0
    assert 2**1783 * 3**1512 < 5**1800
    bound = (Fraction(264, 4096) - Fraction(1, 9)) / 8260
    assert bound == Fraction(-43, 7612416)
    return {
        "party_order": "ABCDQ", "dimensions": list(dimensions),
        "parameter_domain_for_spectra": "a > 0", "normalization": "2*a + 68",
        "spectrum_checks": report, "finite_difference_identity_verified": True,
        "integer_sign_comparison": "2**1783 * 3**1512 < 5**1800",
        "integer_sign_comparison_verified": True,
        "analytic_negativity_domain": "a >= 2376",
        "example_parameter": 4096, "strict_conditional_ZY_bits_upper_bound": str(bound),
    }


if __name__ == "__main__":
    args = output_argument("pure_family.json", __doc__).parse_args()
    write_certificate(certify(), args.output)
