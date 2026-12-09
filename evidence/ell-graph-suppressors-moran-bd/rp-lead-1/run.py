"""Desk test (rp-lead-1) for ell-graph-suppressors-moran-bd: a sanity anchor, NOT progress on the question.

Computes exactly, with fractions, the well-mixed Birth-death fixation probability
Phi_0(r) = (1 - 1/r) / (1 - 1/r^N) for N = 6 and r = 2, and cross-checks it against the
closed-form solution of the birth-death chain (sum of products of death/birth ratios).
Prints ONE JSON line last: {"interval": ["lo", "hi"]} with lo = hi = the exact value.
Python 3.12 standard library only; deterministic; no network."""
import json
from fractions import Fraction

N = 6
r = Fraction(2)

# closed form of the problem statement
phi0 = (1 - 1 / r) / (1 - 1 / r**N)

# independent route: Moran chain on k mutants, death/birth ratio gamma = 1/r at every state,
# fixation from 1 mutant = 1 / (1 + sum_{j=1}^{N-1} prod_{i=1}^{j} gamma)
gamma = 1 / r
denom = Fraction(1)
prod = Fraction(1)
for _ in range(1, N):
    prod *= gamma
    denom += prod
phi_chain = 1 / denom

assert phi0 == phi_chain, (phi0, phi_chain)
print(json.dumps({"interval": [str(phi0), str(phi0)]}))
