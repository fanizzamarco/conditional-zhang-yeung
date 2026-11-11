#!/usr/bin/env python3
"""Exact factorial-ratio certificate for the quasi-uniform type-class witness."""

from collections import Counter
from decimal import Decimal, localcontext
from hashlib import sha256
from math import isqrt

from common import DUAL_ZY, output_argument, write_certificate
from certify_classical_dual import marginal_counts


def primes_through(n):
    sieve = bytearray(b"\x01") * (n + 1)
    sieve[:2] = b"\x00\x00"
    for prime in range(2, isqrt(n) + 1):
        if sieve[prime]:
            sieve[prime * prime::prime] = b"\x00" * (((n - prime * prime) // prime) + 1)
    return [i for i in range(2, n + 1) if sieve[i]]


def balanced_product(items):
    items = list(items)
    while len(items) > 1:
        items = [items[i] * items[i + 1] if i + 1 < len(items) else items[i]
                 for i in range(0, len(items), 2)]
    return items[0] if items else 1


def certify(multiplier=500):
    assert isinstance(multiplier, int) and multiplier > 0
    data, marginals = marginal_counts()
    factorials = Counter()
    for subset, coefficient in DUAL_ZY.items():
        for count in marginals[subset]:
            factorials[multiplier * count] += coefficient
    factorials = {n: c for n, c in factorials.items() if c}
    exponents = {}
    for prime in primes_through(max(factorials)):
        exponent = 0
        for n, coefficient in factorials.items():
            quotient = n
            while quotient:
                quotient //= prime
                exponent += coefficient * quotient
        if exponent:
            exponents[prime] = exponent
    numerator = balanced_product(p**e for p, e in exponents.items() if e > 0)
    denominator = balanced_product(p**(-e) for p, e in exponents.items() if e < 0)
    assert numerator > denominator, "This multiplier does not give the required negative sign"
    with localcontext() as context:
        context.prec = 80
        display = -(Decimal(numerator).ln() - Decimal(denominator).ln()) / Decimal(2).ln()

    def digest(n):
        return sha256(n.to_bytes((n.bit_length() + 7) // 8, "big")).hexdigest()

    return {
        "party_order": "ABCDQ", "type_length": multiplier * data["denominator"],
        "count_multiplier": multiplier, "dual_entropy_coefficients": DUAL_ZY,
        "factorial_coefficients": dict(sorted(factorials.items())),
        "number_of_nonzero_prime_exponents": len(exponents),
        "exact_integer_comparison": "numerator > denominator",
        "numerator_bit_length": numerator.bit_length(),
        "denominator_bit_length": denominator.bit_length(),
        "numerator_sha256_big_endian": digest(numerator),
        "denominator_sha256_big_endian": digest(denominator),
        "conditional_ZY_bits_display": str(display),
    }


if __name__ == "__main__":
    parser = output_argument("type_class.json", __doc__)
    parser.add_argument("--multiplier", type=int, default=500)
    args = parser.parse_args()
    write_certificate(certify(args.multiplier), args.output)
