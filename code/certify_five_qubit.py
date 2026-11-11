#!/usr/bin/env python3
"""Rational interval certificate for a separable five-qubit counterexample.

The sign and full-rank perturbation are certified using integer and Fraction
arithmetic. Decimal display values are not used in any sign comparison.
"""

from fractions import Fraction as F
from functools import lru_cache
from math import isqrt

from common import ZY, load_data, output_argument, write_certificate


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def scale(a, c):
    return (c * a[0], c * a[1]) if c >= 0 else (c * a[1], c * a[0])


def multiply(a, b):
    values = [x * y for x in a for y in b]
    return min(values), max(values)


def sqrt_bounds(x, digits=30):
    assert x >= 0
    denominator = 10**digits
    integer = isqrt(x.numerator * denominator**2 // x.denominator)
    lower = F(integer, denominator)
    return (lower, lower) if lower * lower == x else (lower, F(integer + 1, denominator))


@lru_cache(None)
def log_bounds(x, terms=32):
    assert x > 0
    exponent, reduced = 0, x
    while reduced >= 2:
        reduced /= 2
        exponent += 1
    while reduced < 1:
        reduced *= 2
        exponent -= 1

    def series(z):
        total, power = F(0), z
        for j in range(terms):
            total += 2 * power / (2 * j + 1)
            power *= z * z
        return total, total + 2 * power / ((2 * terms + 1) * (1 - z * z))

    return add(series((reduced - 1) / (reduced + 1)), scale(series(F(1, 3)), exponent))


def entropy_term(lower, upper):
    if upper == 0:
        return F(0), F(0)
    assert lower > 0
    logarithm = log_bounds(lower)[0], log_bounds(upper)[1]
    return scale(multiply((lower, upper), logarithm), -1)


def entropy_blocks(subset, rows):
    indices = ["ABCD".index(letter) for letter in subset]
    blocks = {}
    for row in rows:
        bits, weight, (u, v) = row["bits"], row["weight_numerator"], row["memory_vector"]
        key = tuple(bits[i] for i in indices)
        a, b, d = blocks.get(key, (F(0), F(0), F(0)))
        factor = F(weight, 28 * (u * u + v * v))
        blocks[key] = a + factor * u * u, b + factor * u * v, d + factor * v * v
    total = F(0), F(0)
    for a, b, d in blocks.values():
        trace, determinant = a + d, a * d - b * b
        assert determinant >= 0
        if determinant == 0:
            total = add(total, entropy_term(trace, trace))
            continue
        lower, upper = sqrt_bounds((a - d)**2 + 4 * b * b)
        for lo, hi in (((trace + lower) / 2, (trace + upper) / 2),
                       ((trace - upper) / 2, (trace - lower) / 2)):
            total = add(total, entropy_term(lo, hi))
    return total


def outward(interval, places=18):
    denominator = 10**places
    lower = interval[0].numerator * denominator // interval[0].denominator
    upper = -((-interval[1].numerator * denominator) // interval[1].denominator)
    return [str(F(lower, denominator)), str(F(upper, denominator))]


def certify():
    rows = load_data("five_qubit.json")["rows"]
    assert sum(row["weight_numerator"] for row in rows) == 28
    value = F(0), F(0)
    for subset, coefficient in ZY.items():
        value = add(value, scale(entropy_blocks(subset, rows), coefficient))
    assert value[1] < 0
    log_two = log_bounds(F(2))
    bits = multiply(value, (1 / log_two[1], 1 / log_two[0]))
    eta = F(1, 2**24)
    assert sum(abs(c) for c in ZY.values()) == 22
    assert sum(abs(c) * (len(s) + 1) for s, c in ZY.items()) == 66
    noisy_upper = bits[1] + 627 * eta
    assert noisy_upper < 0
    return {
        "party_order": "ABCDQ", "dimensions": [2, 2, 2, 2, 2],
        "entropy_coefficients": ZY,
        "arithmetic": "integer and rational interval arithmetic",
        "radical_decimal_places": 30, "log_series_terms": 32,
        "conditional_ZY_nats_interval": outward(value),
        "conditional_ZY_bits_interval": outward(bits),
        "conditional_ZY_bits_display": float(sum(bits) / 2),
        "full_rank_noise_fraction": str(eta),
        "full_rank_minimum_eigenvalue_lower_bound": str(eta / 32),
        "full_rank_conditional_ZY_bits_upper_bound": outward((noisy_upper, noisy_upper))[1],
    }


if __name__ == "__main__":
    args = output_argument("five_qubit.json", __doc__).parse_args()
    write_certificate(certify(), args.output)
