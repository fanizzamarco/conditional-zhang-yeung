#!/usr/bin/env python3
"""Exact weighted-variance certificate for the six-product-state analytic witness."""

from collections import defaultdict
from fractions import Fraction
from itertools import product

from common import ZY, output_argument, write_certificate


BRANCHES = [
    ("0100", Fraction(2, 7), 1),
    ("0010", Fraction(1, 7), None),
    ("0110", Fraction(1, 7), -2),
    ("1110", Fraction(1, 7), 0),
    ("1101", Fraction(1, 7), 2),
    ("0111", Fraction(1, 7), 2),
]


def marginal(subset):
    result = defaultdict(Fraction)
    for string, probability, _ in BRANCHES:
        result[tuple(string["ABCD".index(s)] for s in subset)] += probability
    return result


def independent_given(left, right, condition):
    joint = marginal(left + right + condition)
    lc, rc, cond = marginal(left + condition), marginal(right + condition), marginal(condition)
    for values in product("01", repeat=3):
        probability = joint[values]
        l, r, c = values[0:1], values[1:2], values[2:]
        assert probability * cond[c] == lc[l + c] * rc[r + c]
    return True


def certify():
    assert sum(p for _, p, _ in BRANCHES) == 1
    assert all((t is None) == (s[1] == "0") for s, _, t in BRANCHES)
    conditional_independences = {
        "A_independent_C_given_B": independent_given("A", "C", "B"),
        "C_independent_D_given_B": independent_given("C", "D", "B"),
    }
    expected = {
        "A": "2/7", "B": "34/21", "C": "2/21",
        "AB": "11/7", "AC": "0", "BC": "26/21",
        "AD": "0", "BD": "6/7", "CD": "0", "ABC": "8/7", "ABD": "6/7",
    }
    coefficients, blocks = {}, {}
    for subset in ZY:
        groups = defaultdict(list)
        for string, probability, tangent in BRANCHES:
            key = "".join(string["ABCD".index(s)] for s in subset)
            groups[key].append((probability, tangent))
        total, report = Fraction(0), {}
        for key, group in sorted(groups.items()):
            if any(t is None for _, t in group):
                report[key] = {"type": "contains_exceptional_branch", "kernel_coefficient": "0"}
                continue
            weight = sum(p for p, _ in group)
            mean_numerator = sum(p * t for p, t in group)
            variance = sum(p * t * t for p, t in group) - mean_numerator**2 / weight
            assert variance >= 0
            total += variance
            report[key] = {"type": "rank_one_at_zero", "kernel_coefficient": str(variance)}
        assert total == Fraction(expected[subset])
        coefficients[subset] = total
        blocks[subset] = report
    signed_sum = sum(ZY[s] * coefficients[s] for s in ZY)
    assert signed_sum == Fraction(-1, 21)
    return {
        "party_order": "ABCDQ", "dimensions": [2, 2, 2, 2, 2],
        "branches": [{"ABCD": s, "probability": str(p),
                      "memory": "|0>" if t is None else f"(epsilon*({t})|0>+|1>)/sqrt(1+epsilon**2*({t})**2)"}
                     for s, p, t in BRANCHES],
        "normalization_verified": True, "memory_at_zero_is_copy_of_B": True,
        "classical_equality_checks": conditional_independences,
        "conditional_ZY_at_zero": "0",
        "entropy_coefficients": ZY,
        "kernel_variance_coefficients": {s: str(v) for s, v in coefficients.items()},
        "block_variances": blocks,
        "signed_variance_sum": str(signed_sum),
        "conditional_ZY_nats_leading_term": "(1/21)*epsilon**2*ln(epsilon**2)",
        "remainder": "O(epsilon**2)",
        "analytic_negativity": "all sufficiently small nonzero real epsilon",
    }


if __name__ == "__main__":
    args = output_argument("six_branch.json", __doc__).parse_args()
    write_certificate(certify(), args.output)
