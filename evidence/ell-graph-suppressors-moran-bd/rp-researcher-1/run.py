"""Smoke test for the biology desk (ell-graph-suppressors-moran-bd): NOT progress on the open question.

Computes the well-mixed Moran fixation probability Phi_0(r) = (1 - 1/r) / (1 - r^(-N)) exactly, for r = 3 and N = 8
(the order of the l-graph l_8), with fractions.Fraction. Deterministic, standard library only, no network.
Prints ONE JSON line last: {"interval": ["lo", "hi"]} with exact endpoints (here lo = hi, the exact value).
"""
import json
from fractions import Fraction


def phi0(r, n):
    """Exact fixation probability of one mutant of fitness r in a well-mixed population of size n (r != 1)."""
    r = Fraction(r)
    return (1 - 1 / r) / (1 - r ** (-n))


def enclosure():
    v = phi0(3, 8)
    # Independent closed form as a cross-check: (1 - 1/r)/(1 - r^-N) = r^(N-1) (r - 1) / (r^N - 1).
    assert v == Fraction(3 ** 7 * 2, 3 ** 8 - 1)
    return v, v


lo, hi = enclosure()
print(json.dumps({"interval": [str(lo), str(hi)]}))
