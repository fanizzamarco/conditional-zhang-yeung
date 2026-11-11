#!/usr/bin/env python3
"""Exact Sturm and rational-log certificate for the four-term dephasing witness."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import sympy as sp

from common import ZY, output_argument, subset_mask, write_certificate

DELTA = {"A": -1, "B": -1, "C": -1, "AB": 2, "AC": 2, "BC": 2, "ABC": -3}


@lru_cache(None)
def log2_interval(value):
    value = F(value)
    assert value > 0
    exponent = value.numerator.bit_length() - value.denominator.bit_length()
    power_two = F(2)**exponent
    if value < power_two:
        exponent -= 1
        power_two /= 2
    while value >= 2 * power_two:
        exponent += 1
        power_two *= 2
    reduced = value / power_two
    if reduced == 1:
        return F(exponent), F(exponent)

    def logarithm(q):
        z = (q - 1) / (q + 1)
        power, total = z, F(0)
        for j in range(80):
            total += 2 * power / (2 * j + 1)
            power *= z * z
        return total, total + 2 * power / (161 * (1 - z * z))

    lower, upper = logarithm(reduced)
    log_two_lower, log_two_upper = logarithm(F(2))
    return F(exponent) + lower / log_two_upper, F(exponent) + upper / log_two_lower


def fraction(x):
    return F(int(x.p), int(x.q))


def entropy_root_interval(lower, upper):
    if upper == 0:
        return F(0), F(0)
    assert 0 < lower <= upper <= 1
    log_lower = log2_interval(lower)[0]
    log_upper = log2_interval(upper)[1]
    a, b = -lower * log_upper, -upper * log_lower
    denominator = 1 << 100
    lo = a.numerator * denominator // a.denominator
    hi = -((-b.numerator * denominator) // b.denominator)
    return F(lo, denominator), F(hi, denominator)


def certify():
    identity, pauli_x = sp.eye(2), sp.Matrix([[0, 1], [1, 0]])
    plus, minus = (identity + pauli_x) / 2, (identity - pauli_x) / 2
    zero, one = sp.diag(1, 0), sp.diag(0, 1)
    factors = [(plus, plus, plus, plus), (plus, zero, plus, minus),
               (minus, plus, plus, minus), (minus, one, minus, minus)]
    weights = [sp.Rational(n, 16) for n in (7, 3, 1, 5)]
    sigma = sp.zeros(16)
    for weight, local_factors in zip(weights, factors):
        sigma += weight * sp.kronecker_product(*local_factors)
    assert sp.trace(sigma) == 1
    integer = 256 * sigma
    assert all(entry.q == 1 for entry in integer)
    assert sigma.eigenvals() == {sp.Rational(7, 16): 1, sp.Rational(3, 16): 1,
                                sp.Rational(1, 16): 1, sp.Rational(5, 16): 1, sp.Integer(0): 12}
    labels, x = list(product(range(2), repeat=4)), sp.Symbol("x")
    records, entropies, cache = {}, {}, {}
    for subset in ZY:
        mask = subset_mask(subset)
        groups = {}
        for i, label in enumerate(labels):
            key = tuple(label[j] for j in range(4) if mask >> j & 1)
            groups.setdefault(key, []).append(i)
        lower = upper = F(0)
        polynomials = []
        for indices in groups.values():
            matrix = integer.extract(indices, indices)
            polynomial = matrix.charpoly(x).as_poly()
            coefficients = tuple(map(int, polynomial.all_coeffs()))
            polynomials.append(list(coefficients))
            if coefficients not in cache:
                entropy_lower = entropy_upper = F(0)
                roots = []
                for (a, b), multiplicity in polynomial.intervals(eps=sp.Rational(1, 10**45)):
                    a, b = fraction(a) / 256, fraction(b) / 256
                    if b == 0:
                        continue
                    lo, hi = entropy_root_interval(a, b)
                    entropy_lower += int(multiplicity) * lo
                    entropy_upper += int(multiplicity) * hi
                    roots.append({"interval": [str(a), str(b)], "multiplicity": int(multiplicity)})
                cache[coefficients] = entropy_lower, entropy_upper, roots
            lo, hi, _ = cache[coefficients]
            lower += lo
            upper += hi
        entropies[subset] = lower, upper
        records[subset] = {
            "dephased_entropy_bits_interval": [str(lower), str(upper)],
            "block_characteristic_polynomials_for_256_sigma": polynomials,
        }

    def linear(coefficients):
        lower = upper = F(0)
        for subset, coefficient in coefficients.items():
            a, b = entropies[subset]
            lower += coefficient * (a if coefficient >= 0 else b)
            upper += coefficient * (b if coefficient >= 0 else a)
        return lower, upper

    lower, upper = linear(ZY)
    delta_lower, delta_upper = linear(DELTA)
    assert F(-12219, 10**6) < lower <= upper < F(-12218, 10**6)
    assert delta_lower > 0
    diagonal = [fraction(sigma[i, i]) for i in range(16)]
    assert diagonal == [F(7 if label[1] == 0 else 9, 128) for label in labels]
    return {
        "party_order": "ABCD", "source_dimensions": [2, 2, 2, 2],
        "cq_dimensions_ABCDQ": [2, 2, 2, 2, 4],
        "weights": [str(w) for w in weights],
        "product_states": ["++++", "+0+-", "-++-", "-1--"],
        "sigma_denominator": 256,
        "sigma_integer_numerator": [list(map(int, integer.row(i))) for i in range(16)],
        "classical_distribution": "A,C,D independent fair bits; B independent with P(B=0)=7/16",
        "conditional_ZY_bits_interval": [str(lower), str(upper)],
        "conditional_ZY_bits_display": float((lower + upper) / 2),
        "conditional_delta_bits_interval": [str(delta_lower), str(delta_upper)],
        "conditional_delta_bits_display": float((delta_lower + delta_upper) / 2),
        "readable_conditional_ZY_bits_interval": ["-0.012219", "-0.012218"],
        "marginals": records, "distinct_characteristic_polynomials": len(cache),
        "root_certificates": [{"polynomial": list(k), "roots": v[2]} for k, v in cache.items()],
    }


if __name__ == "__main__":
    args = output_argument("dephasing.json", __doc__).parse_args()
    write_certificate(certify(), args.output)
