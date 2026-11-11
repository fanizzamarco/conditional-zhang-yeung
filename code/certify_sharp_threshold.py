#!/usr/bin/env python3
"""Faithful qubit-memory certificate at beta=449/100, using 220-digit intervals."""

from fractions import Fraction as F
from itertools import product

from common import ZY, TOTAL_CORRELATION, output_argument, write_certificate
from decimal_interval import Interval


def rational_interval(x):
    return Interval(x.numerator) / x.denominator


def binary_probability(e, x, q):
    return 1 - q if x == e else q


def entropy_block(block):
    a, b, d = block
    assert a > 0 and d > 0 and a * d > b * b
    trace = rational_interval(a + d)
    radical = rational_interval((a - d)**2 + 4 * b * b).sqrt()
    result = Interval(0)
    for value in ((trace - radical) / 2, (trace + radical) / 2):
        assert value.lo > 0
        result -= value * value.log()
    return result


def certify():
    q = delta = F(1, 100000)
    epsilon = q**8
    blocks = {}
    for a, b, c, d in product(range(2), repeat=4):
        p = [binary_probability(e, a, q) * binary_probability(e, b, q)
             * binary_probability(e, c, q) for e in (0, 1)]
        pair = [binary_probability(e, a, q) * binary_probability(e, b, q) for e in (0, 1)]
        diagonal = [p[e] * (1 + (-1)**(d + e) * delta) / 4 for e in (0, 1)]
        w = (p[0] + p[1]) / 2 + (-1)**d * (pair[0] - pair[1]) / (4 * delta)
        blocks[(a, b, c, d)] = diagonal[0], epsilon * w, diagonal[1]
    assert sum(block[0] + block[2] for block in blocks.values()) == 1
    minimum_determinant = min(a * d - b * b for a, b, d in blocks.values())
    assert minimum_determinant > 0
    entropies = {}
    for mask in range(16):
        subset = "".join("ABCD"[i] for i in range(4) if mask >> i & 1)
        indices = tuple("ABCD".index(letter) for letter in subset)
        grouped = {}
        for key, value in blocks.items():
            label = tuple(key[i] for i in indices)
            old = grouped.get(label, (F(0), F(0), F(0)))
            grouped[label] = tuple(a + b for a, b in zip(old, value))
        entropies[subset] = sum((entropy_block(block) for block in grouped.values()), Interval(0))
    zy = sum((c * entropies[s] for s, c in ZY.items()), Interval(0))
    total = sum((c * entropies[s] for s, c in TOTAL_CORRELATION.items()), Interval(0))
    value = zy + 49 * total / 100
    assert total.lo > 0 and value.hi < 0
    log_two = Interval(2).log()
    return {
        "party_order": "ABCDQ", "dimensions": [2, 2, 2, 2, 2],
        "q": str(q), "delta": str(delta), "epsilon": str(epsilon), "beta": "449/100",
        "normalization_verified": True, "number_of_positive_definite_blocks": len(blocks),
        "minimum_block_determinant": str(minimum_determinant),
        "decimal_precision": 220,
        "conditional_ZY_nats_interval": zy.endpoints(),
        "conditional_total_correlation_nats_interval": total.endpoints(),
        "conditional_F_beta_nats_interval": value.endpoints(),
        "conditional_ZY_bits_interval": (zy / log_two).endpoints(),
        "conditional_total_correlation_bits_interval": (total / log_two).endpoints(),
        "conditional_F_beta_bits_interval": (value / log_two).endpoints(),
        "marginal_entropy_nats_intervals": {s + "Q": h.endpoints() for s, h in entropies.items()},
    }


if __name__ == "__main__":
    args = output_argument("sharp_threshold.json", __doc__).parse_args()
    write_certificate(certify(), args.output)
