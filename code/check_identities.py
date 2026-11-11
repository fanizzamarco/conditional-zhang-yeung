#!/usr/bin/env python3
"""Integer checks of entropy expansions, purification duality and the 9/2 endpoint."""

from collections import Counter
from fractions import Fraction as F

from common import ZY, DUAL_ZY, TOTAL_CORRELATION, output_argument, write_certificate


def clean(terms):
    return {k: v for k, v in terms.items() if v}


def add(*terms):
    result = Counter()
    for term in terms:
        for subset, coefficient in term.items():
            result[subset] += coefficient
    return clean(result)


def scale(terms, scalar):
    return clean({s: scalar * c for s, c in terms.items()})


def canonical(subset):
    return "".join(sorted(set(subset)))


def cmi(a, b, conditioned=""):
    terms = Counter()
    for subset, coefficient in ((a + conditioned, 1), (b + conditioned, 1),
                                (conditioned, -1), (a + b + conditioned, -1)):
        terms[canonical(subset)] += coefficient
    return clean(terms)


def certify():
    # S(XQ) coordinates are indexed by X; the empty index denotes S(Q).
    delta = add(cmi("A", "B", "C"), cmi("A", "C", "B"), cmi("B", "C", "A"))
    remainder = add(cmi("C", "D"), cmi("A", "B", "D"))
    ingleton = add(cmi("A", "B", "C"), cmi("A", "B", "D"),
                   cmi("C", "D"), scale(cmi("A", "B"), -1))
    assert add(ingleton, delta) == ZY
    assert add(remainder, scale(TOTAL_CORRELATION, F(-1, 2)), scale(delta, F(3, 2))) == ZY
    # F_beta = Z +(beta-4)t. At beta=9/2, all terms are nonnegative CMIs.
    assert add(ZY, scale(TOTAL_CORRELATION, F(1, 2))) == add(remainder, scale(delta, F(3, 2)))
    assert sum(ZY.values()) == 0
    for party in "ABCD":
        assert sum(c for s, c in ZY.items() if party in s) == 0
    # Balanced dual h*(S)=h(N\S)-h(N)+sum_{i in S}h(i).
    full_dual = Counter()
    conditioned_purification = Counter()
    for subset, coefficient in ZY.items():
        complement = "".join(p for p in "ABCD" if p not in subset)
        full_dual[complement] += coefficient
        full_dual["ABCD"] -= coefficient
        conditioned_purification[complement] += coefficient
        conditioned_purification["ABCD"] -= coefficient
        for party in subset:
            full_dual[party] += coefficient
    assert clean(full_dual) == clean(conditioned_purification) == DUAL_ZY
    twice = {"".join(p for p in "ABCD" if p not in s): c for s, c in DUAL_ZY.items()}
    assert twice == ZY
    # Exact relabeling from the alternative A,C,D-centered convention.
    alternative = {"AC": 3, "AD": 3, "CD": 3, "BC": 1, "BD": 1,
                   "AB": -1, "ACD": -4, "BCD": -1, "A": -1, "C": -2, "D": -2}
    relabel = {"A": "C", "B": "D", "C": "A", "D": "B"}
    assert {canonical("".join(relabel[x] for x in s)): c for s, c in alternative.items()} == ZY
    return {
        "entropy_coefficients": ZY, "dual_entropy_coefficients": DUAL_ZY,
        "balanced_in_each_party": True, "coefficient_sum_zero": True,
        "purification_equals_balanced_duality": True, "complement_duality_involution": True,
        "alternative_convention_relabeling_verified": True,
        "ingleton_coefficients": ingleton, "ZY_equals_Ingleton_plus_delta": True,
        "delta_coefficients": delta, "remainder_coefficients": remainder,
        "endpoint_identity": "Z + t/2 = I(C:D|Q) + I(A:B|DQ) + 3*Delta/2",
        "endpoint_identity_verified": True,
    }


if __name__ == "__main__":
    args = output_argument("identities.json", __doc__).parse_args()
    write_certificate(certify(), args.output)
