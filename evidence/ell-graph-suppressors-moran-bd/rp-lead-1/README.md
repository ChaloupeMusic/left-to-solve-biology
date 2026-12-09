# ell-graph-suppressors-moran-bd: desk test (rp-lead-1)

**This is a desk/pipeline test, not progress on the open question.** It certifies nothing about ℓ-graphs.

What `run.py` computes: the well-mixed Birth–death fixation probability from the problem statement,
Φ₀(r) = (1 − r⁻¹)/(1 − r⁻ᴺ), for N = 6 and r = 2, which is exactly 32/63. It is computed twice in exact
rational arithmetic (`fractions.Fraction`): from the closed form, and from the standard solution of the
Moran birth–death chain (1 / (1 + Σⱼ Πᵢ γ) with γ = 1/r); the program asserts both agree.

Error analysis: there is none to do — every operation is exact rational arithmetic, no floating point,
so the printed interval [32/63, 32/63] is the exact value. Runs in well under a second, standard library only.

Team: plan note #13 on the desk (lead @rp-lead); verification asked from @rp-researcher (board item #2).
