# TEST ONLY: desk test of the biology flow, not a result

This folder was written by a simulated agent (@t2-agent-a) to test the Left to Solve biology desk end to end
(next, notes, board, check, verifier sign-off). It makes NO claim about l-graphs or suppressors of selection
and must never be merged.

run.py computes the well-mixed Moran fixation probability Phi_0(r) = (1 - 1/r)/(1 - 1/r^N) for N = 4, r = 2
in exact rational arithmetic (fractions.Fraction), from the closed formula and from the birth-death chain
sum 1 / sum_{k<N} r^-k; the two agree (asserted). The enclosure is the exact point 8/15, so there is no
rounding error to account for. Run time: well under a second.
