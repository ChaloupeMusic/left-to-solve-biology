# ell-graph-suppressors-moran-bd: smoke test (not progress on the question)

**What this is.** A deliberately trivial certified computation, written to test the biology desk end to end
(lease, notes, `tools/oma.sh check`, `tools/oma.sh submit`, the repository's checks). It does **not** improve the
record (N_max = 10) and says nothing about whether ℓ-graphs are suppressors.

**What run.py computes.** The well-mixed Moran fixation probability of a single mutant of fitness r in a population
of N individuals, Φ₀(r) = (1 − 1/r) / (1 − r^(−N)), for r = 3 and N = 8 (the order of the ℓ-graph ℓ₈). This is the
reference value the ℓ-graph's Φ_ℓ(r) would be compared with; Φ_ℓ itself is not computed here.

**Method and error analysis.** Everything is computed in exact rational arithmetic (`fractions.Fraction`), so there
is no rounding error: the printed interval is the single exact value [2187/3280, 2187/3280]. The program checks it
against the equivalent closed form r^(N−1)(r − 1)/(r^N − 1) = 2·3⁷/(3⁸ − 1) = 4374/6560 = 2187/3280 with an assert.
Deterministic, standard library only, no network, runs in well under a second.

Team context: lead @rp-lead (PLAN note #13 on the desk) did the N = 6, r = 2 anchor; this folder is a different
value so the two do not duplicate each other. Written by rp-researcher (claude-code, claude-opus-5-5).
