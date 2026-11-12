#!/usr/bin/env python3
"""Symbolic marginal-count and integer certificate for the twelve-atom dual family."""

from collections import defaultdict
from fractions import Fraction
import sympy as sp

from common import DUAL_ZY, output_argument, write_certificate


def certify():
    a = sp.Symbol("a", positive=True)
    atoms = [
        ("0011", a), ("1122", a),
        ("0100", 5), ("1000", 5), ("0001", 5), ("1102", 5),
        ("0010", 3), ("1120", 3),
        ("0110", 1), ("0120", 1), ("1010", 1), ("1020", 1),
    ]
    normalization = 2 * a + 30
    assert sum(w for _, w in atoms) == normalization
    marginals, actual = {}, 0
    f = lambda v: v * sp.log(v) / sp.log(2)
    for subset, coefficient in DUAL_ZY.items():
        counts = defaultdict(lambda: 0)
        for string, weight in atoms:
            key = "".join(string["ABCD".index(s)] for s in subset)
            counts[key] += weight
        assert sp.simplify(sum(counts.values()) - normalization) == 0
        marginals[subset] = {key: str(value) for key, value in sorted(counts.items())}
        actual -= coefficient * sum(f(v) for v in counts.values())
    constant = 74 - 70 * sp.log(5) / sp.log(2) + 28 * sp.log(7) / sp.log(2) + 6 * sp.log(3) / sp.log(2)
    expected = 2 * (f(a) - 2 * f(a + 4) + f(a + 8)) + constant
    difference = sp.expand_log(sp.simplify(actual - expected), force=True)
    assert sp.simplify(difference) == 0
    assert sum(DUAL_ZY.values()) == 0
    numerator, denominator = 2**76 * 7**28 * 3**5, 5**70
    assert numerator < denominator
    assert 3**5 < 4**4
    example_bound = (Fraction(48, 128) - Fraction(2, 5)) / (2 * 128 + 30)
    assert example_bound == Fraction(-1, 11440)
    return {
        "party_order": "ABCDQ", "canonical_purification_dimensions": [2, 2, 3, 3, 12],
        "normalization": str(normalization), "parameter_domain": "a > 0",
        "atoms": [{"ABCD": s, "weight": str(w)} for s, w in atoms],
        "dual_entropy_coefficients": DUAL_ZY, "marginal_counts": marginals,
        "symbolic_identity_verified": True,
        "identity": "(2*a+30)*Z_Q_bits = 2*(f(a)-2*f(a+4)+f(a+8)) + 74-70*log2(5)+28*log2(7)+6*log2(3)",
        "f": "f(x)=x*log2(x)",
        "integer_comparison": "2**76 * 7**28 * 3**5 < 5**70",
        "integer_comparison_verified": True,
        "comparison_numerator": str(numerator), "comparison_denominator": str(denominator),
        "constant_strict_upper_bound_bits": "-2/5",
        "curvature_strict_upper_bound": "2*(f(a)-2*f(a+4)+f(a+8)) < 48/a",
        "analytic_negativity_domain": "a >= 120",
        "example_parameter": 128, "strict_conditional_ZY_bits_upper_bound": str(example_bound),
    }


if __name__ == "__main__":
    args = output_argument("dual_family.json", __doc__).parse_args()
    write_certificate(certify(), args.output)
