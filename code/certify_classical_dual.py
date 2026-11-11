#!/usr/bin/env python3
"""Integer prime-power certificate for a ten-atom dual Zhang--Yeung witness."""

from collections import Counter
from decimal import Decimal, localcontext
from math import prod

from common import DUAL_ZY, load_data, output_argument, write_certificate


def prime_factors(n):
    factors = {}
    prime = 2
    while prime * prime <= n:
        while n % prime == 0:
            factors[prime] = factors.get(prime, 0) + 1
            n //= prime
        prime += 1
    if n > 1:
        factors[n] = factors.get(n, 0) + 1
    return factors


def marginal_counts():
    data = load_data("classical_counts.json")
    assert sum(row["count"] for row in data["atoms"]) == data["denominator"] == 1999
    result = {}
    for subset in DUAL_ZY:
        indices = ["ABCD".index(letter) for letter in subset]
        counts = Counter()
        for row in data["atoms"]:
            counts[tuple(row["values"][i] for i in indices)] += row["count"]
        result[subset] = sorted(counts.values())
    return data, result


def certify():
    data, marginals = marginal_counts()
    exponents = Counter()
    for subset, coefficient in DUAL_ZY.items():
        for count in marginals[subset]:
            for prime, exponent in prime_factors(count).items():
                exponents[prime] += coefficient * count * exponent
    assert sum(DUAL_ZY.values()) == 0
    numerator = prod(p**e for p, e in exponents.items() if e > 0)
    denominator = prod(p**(-e) for p, e in exponents.items() if e < 0)
    assert numerator > denominator
    with localcontext() as context:
        context.prec = 90
        display = -sum(Decimal(e) * Decimal(p).ln() for p, e in exponents.items())
        display /= Decimal(data["denominator"]) * Decimal(2).ln()
    return {
        "party_order": "ABCDQ", "dimensions": [3, 3, 2, 4, 10],
        "normalizing_integer": data["denominator"], "atoms": data["atoms"],
        "dual_entropy_coefficients": DUAL_ZY, "marginal_counts": marginals,
        "prime_exponents": {str(p): e for p, e in sorted(exponents.items()) if e},
        "exact_integer_comparison": "numerator > denominator",
        "numerator_bit_length": numerator.bit_length(),
        "denominator_bit_length": denominator.bit_length(),
        "conditional_ZY_bits_display": str(display),
    }


if __name__ == "__main__":
    args = output_argument("classical_dual.json", __doc__).parse_args()
    write_certificate(certify(), args.output)
