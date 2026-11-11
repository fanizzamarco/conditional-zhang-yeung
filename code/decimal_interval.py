"""Outward-rounded intervals for finite matrix entropy certificates.

Arithmetic uses directed rounding. Correctly rounded logarithms and square
roots are enlarged by one representable number at each endpoint.
"""

from decimal import Context, Decimal, ROUND_CEILING, ROUND_FLOOR

DOWN = Context(prec=220, rounding=ROUND_FLOOR)
UP = Context(prec=220, rounding=ROUND_CEILING)
NEAR = Context(prec=220)


class Interval:
    def __init__(self, lo, hi=None):
        self.lo = Decimal(lo)
        self.hi = Decimal(lo if hi is None else hi)
        assert self.lo <= self.hi

    @staticmethod
    def coerce(x):
        return x if isinstance(x, Interval) else Interval(x)

    def __add__(self, other):
        other = self.coerce(other)
        return Interval(DOWN.add(self.lo, other.lo), UP.add(self.hi, other.hi))

    __radd__ = __add__

    def __neg__(self):
        return Interval(self.hi.copy_negate(), self.lo.copy_negate())

    def __sub__(self, other):
        return self + -self.coerce(other)

    def __rsub__(self, other):
        return self.coerce(other) + -self

    def __mul__(self, other):
        other = self.coerce(other)
        lower = [DOWN.multiply(x, y) for x in (self.lo, self.hi) for y in (other.lo, other.hi)]
        upper = [UP.multiply(x, y) for x in (self.lo, self.hi) for y in (other.lo, other.hi)]
        return Interval(min(lower), max(upper))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = self.coerce(other)
        assert other.lo > 0 or other.hi < 0
        return self * Interval(DOWN.divide(Decimal(1), other.hi), UP.divide(Decimal(1), other.lo))

    def __rtruediv__(self, other):
        return self.coerce(other) / self

    def log(self):
        assert self.lo > 0
        return Interval(NEAR.next_minus(NEAR.ln(self.lo)), NEAR.next_plus(NEAR.ln(self.hi)))

    def sqrt(self):
        assert self.lo >= 0
        return Interval(NEAR.next_minus(NEAR.sqrt(self.lo)), NEAR.next_plus(NEAR.sqrt(self.hi)))

    def endpoints(self):
        return [str(self.lo), str(self.hi)]
