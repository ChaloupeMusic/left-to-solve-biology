"""TEST ONLY (desk test of 9 Dec 2026, not a result on ell-graphs).

Computes, in exact rational arithmetic, the well-mixed Moran fixation probability
Phi_0(r) = (1 - 1/r) / (1 - 1/r^N) for N = 4, r = 2, twice: from the closed formula and from
the birth-death chain sum 1 / sum_{k=0}^{N-1} r^{-k}. Both must agree; the interval is the point."""
import json
from fractions import Fraction

N, r = 4, Fraction(2)


def enclosure():
    closed = (1 - 1 / r) / (1 - 1 / r**N)
    chain = 1 / sum(r**-k for k in range(N))
    assert closed == chain, (closed, chain)
    return closed, closed


lo, hi = enclosure()
print(json.dumps({"interval": [str(Fraction(lo)), str(Fraction(hi))]}))
