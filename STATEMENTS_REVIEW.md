# Draft Lean statements for the 13 Lean-track problems: review notes

Branch `qa/agent-j`, agent J, 10 Dec 2026. **Drafts for a human Formalizer or maintainer to review.** Nothing is
solved, and nothing here should be merged to `main` without a line-by-line review of each translation. A machine can
check that a statement compiles, but not that it says what the problem says.

## Toolchain check

- Lean v4.33.1 (elan) with the Mathlib v4.33.1 build cache (`lake exe cache get`), as pinned in this repository.
- `lake build Statements` succeeds: all 13 modules build.
- `python3 -I tools/guard.py Statements/<id>.lean` returns **accepted** for all 13. Each file compiles with
  `lake env lean`, the only warning is `declaration uses 'sorry'`, the theorem is declared as
  `Bio.<ident>.statement`, and its axioms are within propext, Classical.choice and Quot.sound, plus sorryAx.
- Each file is self-contained. The guard allows only `import Mathlib` and forbids `notation`, string interpolation
  and similar constructs, so every definition is written out in the file.

**Sanity checks (floating point / CAS, not proofs).** These were run to catch statements that would be accidentally
false or vacuous:

- *Luria.* mpmath at 30 digits finds exactly one sign change of `ψ_γ(i+1) - ψ_γ(i+2)` for γ in (0, 100), for
  i = 0..3. The roots are at about 0.285, 0.180, 0.135 and 0.105, matching γ_0..γ_3. For three values of γ in
  (γ₁, γ₀), `ψ_γ(n)` rises from n = 1 to n = 2 and is nonincreasing for 2 ≤ n < 400.
- *Oncolytic.* On a log grid N ∈ [10⁻⁸, ~6.3], there is exactly one positive equilibrium, and the sign of `H`
  (computed from the characteristic polynomial, as in the file) changes exactly once, between 7.9·10⁻⁴ and
  10⁻³. So the `IsLeast` set defining N₀ should be the single point N₀ ≈ 8.19·10⁻⁴, and the statement is not
  vacuous.
- *Prion.* sympy confirms that the printed `(V∞, 1, Q∞)` is an equilibrium of the vector field in the file, for all
  parameter values.

**Test suite note.** `tests/test_biology_evidence.py` passes on `main` and has **1 failure on this branch**: the case
"lean: sorry refused; a proof needs an accepted statement". The cause is that the test takes the first Lean problem,
`glucose-insulin-sdm-global-stability`, and assumes it has no statement. Before any `Statements/*.lean` is merged,
the test needs a fixture problem that has no statement. All other `tests/test_*.py` pass. `test_biology_guard_lean`
is skipped because `BIO_TEST_LEAN` is unset.

## Conventions shared by the ODE and DDE statements

- **GAS** means Lyapunov stability (an ε-η statement in the max norm of the coordinates) together with convergence
  of every solution that starts in the stated domain. Some problems ask only for convergence (oncolytic (a)); those
  state only that.
- **Solution** means functions on `[0, ∞)` with right derivatives (`HasDerivWithinAt … (Set.Ici t) t`) given by
  the vector field. Quantifying over global forward solutions assumes forward completeness. That is standard and
  provable for these dissipative positive systems, but it is a modelling choice the reviewer should accept or
  reject. If no global solution existed, the convergence clause would hold vacuously. That cannot happen here
  (global existence is true), but a reviewer may prefer to add an existence clause.
- Numerical parameters are exact decimals, e.g. `(3.22581 : ℝ)`, exactly as printed in the problem files.
- Where the problem says "the unique positive equilibrium", the statement asserts `∃ E` positive equilibrium with
  the GAS property. Uniqueness then follows from attractivity.

## Summary table

| # | id | file | faithful? | one-line note |
|---|----|------|-----------|---------------|
| 1 | glucose-insulin-sdm-global-stability | `Statements/glucose-insulin-sdm-global-stability.lean` | yes (main question; stretch goal not stated) | GAS for subjects 7 and 27 at their fitted delays; phase space C([-τ,0]) × ℝ with positive history |
| 2 | group-testing-hu-hwang-wang-cutoff | `Statements/group-testing-hu-hwang-wang-cutoff.lean` | yes for the Lean target; **doubt** on "explicit" | `∃ c : ℚ, c > 21/8 ∧ ∀ d ≥ 1, d < n ≤ c d → M(d,n) = n-1`; the full conjecture (c = 3) is not stated |
| 3 | hexagonal-grid-firefighter-one-per-turn | `Statements/hexagonal-grid-firefighter-one-per-turn.lean` | yes (negative direction, as the problem assigns to Lean) | brick-wall model of the honeycomb on ℤ²; fire never stops for any strategy |
| 4 | household-herd-immunity-hd-exceeds-hc | `Statements/household-herd-immunity-hd-exceeds-hc.lean` | **doubt** (needs a check against the paper) | definitions transcribed from Ball–Critcher–Neal–Sirl 2023 (read for this draft); `R̂_DI` is spelled out from the proof of Thm 4.11 |
| 5 | luria-delbruck-dsd-threshold | `Statements/luria-delbruck-dsd-threshold.lean` | yes | main target (sequence γ_i), not just the γ > γ₀ warm-up |
| 6 | multitype-final-size-detailed-balance-k3 | `Statements/multitype-final-size-detailed-balance-k3.lean` | yes for the first target (k = 3, \|A\| = 3); **doubt** on "argmax" reading | definitions from arXiv:2602.23885v2 (read for this draft): eq. (3), f_i, Thm 3.5 τ*, Conj. 3.1 |
| 7 | nimfa-sis-decay-complete-graph-bound | `Statements/nimfa-sis-decay-complete-graph-bound.lean` | yes | λ₁ as the max Rayleigh quotient; every simple graph with ≥ 1 edge |
| 8 | oncolytic-virotherapy-abernathy-conjecture | `Statements/oncolytic-virotherapy-abernathy-conjecture.lean` | yes for part (a) only; **doubt** on the N₀ encoding | (b), the attracting periodic orbit, is not stated |
| 9 | persistent-phylogeny-1-dollo-complexity | `Statements/persistent-phylogeny-1-dollo-complexity.lean` | **doubt** (complexity theory in Mathlib is thin) | `InP ∨ (InNP ∧ NPHard)` via `Turing.TM2ComputableInPolyTime`, explicit encodings, 3-SAT reduction |
| 10 | prion-general-incidence-global-stability | `Statements/prion-general-incidence-global-stability.lean` | yes | GAS on the open octant for R₀ > 1 and (p < 1 or δ < μ) |
| 11 | random-edge-auso-semismooth-fitness-landscape | `Statements/random-edge-auso-semismooth-fitness-landscape.lean` | yes for "improve either bound"; the 2^{o(n)} sub-question is not stated | (upper c^n with c < 1.8) ∨ (lower 2^{a n^α} with α > 1/2) |
| 12 | ross-macdonald-waning-immunity-global-stability | `Statements/ross-macdonald-waning-immunity-global-stability.lean` | yes, with the domain caveat | GAS of a positive equilibrium for initial states in the open positive orthant, R₀ > 1, r₂ > 0, δ ≥ 0 |
| 13 | smoluchowski-self-similar-uniqueness | `Statements/smoluchowski-self-similar-uniqueness.lean` | **doubt** (concrete first target only; function class is a choice) | uniqueness of weak mass-M profiles for K₁ = x^½y^-½ + x^-½y^½ **or** K₂ = (xy)^¼ |

"Faithful = yes" means I believe the Lean text states exactly the open question named in the note column, without
a weaker or easier variant and without hidden assumptions. It is still a single drafter's judgement.

## Per-problem notes

### 1. glucose-insulin-sdm-global-stability (confidence: moderate-high)
- **Informal.** For the fitted parameter sets of subjects 7 and 27 (Li et al. 2012) at their fitted delays, the
  positive equilibrium of `G' = b - eG - aGI`, `I' = d f(G(t-τ)) - cI`, with `f(x) = x^γ/(α^γ + x^γ)`, is GAS for
  positive continuous initial histories.
- **Mapping.**
  - `Params` holds a, b, c, d, e, α, γ, τ, and `f` uses `Real.rpow`.
  - `IsPosEq` gives the two equilibrium equations, with `Gb, Ib > 0`.
  - `IsSolution` requires `G` continuous on `[-τ, ∞)`, positive on `[-τ, 0]`, `I(0) > 0`, and right derivatives
    for `t ≥ 0`.
  - `GAS` is Lyapunov stability, using the sup of `|G - Gb|` over the history and `|I(0) - Ib|`, together with
    convergence of every solution.
  - `subject7` and `subject27` hold the exact decimals. The statement is the conjunction for both subjects.
- **Choices.**
  - The phase space is C([-τ,0]) × ℝ, because the I equation has no delay.
  - Decimals are read as exact rationals.
  - The stretch goal (all τ < τ₀, or a periodic orbit) is not included.

### 2. group-testing-hu-hwang-wang-cutoff (confidence: high for the encoding, moderate for the target)
- **Informal.** The problem's Lean main target: `M(d,n) = n - 1` for all `d ≥ 1` and all `d < n ≤ c·d`, for an
  explicit constant `c > 21/8`.
- **Mapping.**
  - Adaptive algorithms are binary decision trees `Tree n`. A node tests a `Finset (Fin n)`; a positive answer goes
    left. A leaf outputs a set.
  - `Correct d` means the output is right for every `d`-subset.
  - `tests` is the path length.
  - `M d n` is `sInf` of the worst-case test counts over correct trees.
- **Choices / doubt.**
  - "Explicit c" cannot be expressed formally. The statement is `∃ c : ℚ, 21/8 < c ∧ …`, and the reviewer should
    decide whether to demand a concrete numeral instead, e.g. replace `∃ c` by a fixed `c` chosen by the prover in
    a later statement revision.
  - The full Hu–Hwang–Wang conjecture (n ≤ 3d) is deliberately not stated, because the problem's Lean target is the
    weaker explicit-c version. If the maintainers want the full conjecture, replace `∃ c …` by `3`.

### 3. hexagonal-grid-firefighter-one-per-turn (confidence: high)
- **Informal.** Messinger / GKP Conjecture 5: one vaccination per turn cannot contain an outbreak on the hexagonal
  grid. The problem assigns this negative direction to Lean; the positive direction is the certified track.
- **Mapping.**
  - `Adj` is the brick-wall honeycomb: horizontal neighbours, plus one vertical neighbour chosen by the parity of
    x + y. It is 3-regular and symmetric.
  - `state p t` holds (burning, protected) after t turns. Each turn first protects `p t`, then spreads the fire to
    every unprotected neighbour.
  - The statement is: for every sequence `p`, `B(t+1) ≠ B(t)` for all t.
- **Choices.**
  - An open-loop strategy (a sequence) suffices because the game is deterministic.
  - Protecting a burning or already protected vertex is a legal but wasted move, so allowing it does not change
    the answer.
  - The fire starts at (0,0). The honeycomb is vertex-transitive, so the starting vertex does not matter.
  - Containment means the burning set stops growing at some turn; B is monotone, so once it stops it stays stopped.

### 4. household-herd-immunity-hd-exceeds-hc (confidence: moderate; marked doubt)
- **Informal.** For every common household size `n ≥ 4`, every infectious-period law, and all `λ_G, λ_L > 0` with
  `R_* > 1`: `h̃_D > h_C`.
- **Source.** I read J. Math. Biol. 87:83 (open access) for this draft. The statement uses:
  - eq. (2.1)–(2.2) for `R_*`, `μ_n` and `β_k`;
  - Sect. 2.3 for `μ̃_n(λ_L,π)`, eq. (2.4) for `z`, and eq. (2.5) for `P_{n,v}`;
  - eq. (3.1) for `R̂_U` and `h_C`;
  - Sect. 3.2.2 for `κ̂` (the least κ ∈ (R_*⁻¹, 1] with `R̂_DI(κ) ≤ 1`) and `h̃_D = z(κ̂)`;
  - Theorem 4.11 and the conjecture "holds for all n > 1".
- **Mapping.**
  - `ν` is the law of `T_I`: a probability measure on [0,∞) with finite positive mean.
  - `φ` is its Laplace transform.
  - `β` and `P` are passed as functions satisfying their triangular defining systems. The diagonal coefficients are
    nonzero, so the solutions are unique and this is equivalent to defining them recursively.
- **Doubt.**
  - The paper does not display a formula for `R̂_DI`. I used `R̂_DI = λ_G E[T_I] Σ_v P_v (n-v)/n μ_{n-v}`, which
    mirrors (3.1) and the expression used in the proof of Thm 4.11.
  - `κ̂` is encoded with `IsLeast`; that makes the statement vacuous if no least element exists, and continuity
    should rule that out.
  - The conjecture is stated for an arbitrary T_I law, as in Thm 4.11. The problem's first targets (n = 4 with
    Exp(1) or constant T_I) are special cases.

### 5. luria-delbruck-dsd-threshold (confidence: high)
- **Informal.** There is a sequence γ_i such that:
  - γ_i is the unique positive root of `ψ_γ(i+1) = ψ_γ(i+2)`;
  - γ_i is strictly decreasing and tends to 0;
  - for γ ∈ (γ_{i+1}, γ_i), the sequence `ψ_γ(n)` for n ≥ 1 is unimodal with its maximum at i+2.
- **Mapping.** `ψ γ x = x (x^-γ - (x+1)^-γ)` with `Real.rpow`. "Unimodal with max at i+2" is encoded as strictly
  increasing on 1..i+2 and nonincreasing from i+2 on.
- **Choice.** Strict increase before the mode is my reading of "unimodal with its maximum at n = i+2" and of the
  verify_note's "increases up to n = i+2". If the reviewer wants only weak increase, change `<` to `≤`.

### 6. multitype-final-size-detailed-balance-k3 (confidence: moderate-high; marked doubt on one reading)
- **Informal.** Conjecture 3.1 of Bizzotto–Ball–Britton for k = 3 and A = {1,2,3}, the problem's first target. If
  the maximiser M of τ̄ over M^DB_{π,r} lies in the interior of M^DB_{π,r}, then there is c > 0 with τ_i > 0 and
  `1/(1-τ_i) - r_i = c` for all i, and τ̄ = τ* of Theorem 3.5.
- **Source.** arXiv:2602.23885v2, which I read for this draft:
  - eq. (3) for the final size;
  - `f_i = 1/(1-τ_i) - r_i` (13), used in Thm 3.7;
  - Thm 3.5: `τ* = Σ π_i [1 - λ*/(1+λ* r_i)]_+`, with λ* the positive root of eq. (11).
- **Mapping.**
  - `Adm` requires nonnegativity, detailed balance and the row sums.
  - `IsFinalSize` is the componentwise-greatest solution in [0,1]³.
  - "interior" is Mathlib's `intrinsicInterior ℝ`, i.e. the relative interior. With A = full set, M^DB(A) = M^DB.
- **Doubt.**
  - "M = argmax" is read as **unique** maximiser. Without uniqueness the conjecture is trivially false when every
    r_i ≤ 1: then τ ≡ 0, every M is a maximiser, and τ_i > 0 fails.
  - The |A| < 3 cases are not included. The problem calls |A| = 2 known and gives k = 3, |A| = 3 as the first
    target.
  - The clause `τ̄ = τ*` is stated as: for every λ > 0 solving (11), τ̄ = τ*(λ). The paper proves the root is unique
    when some r_i > 1, which the hypotheses force.

### 7. nimfa-sis-decay-complete-graph-bound (confidence: high)
- **Informal.** For every graph G, from the all-infected state at `τ = 1/λ₁(A)`, the NIMFA prevalence satisfies
  `y(t) ≤ 1/(1+t)` for all t ≥ 0. This is the content part of Conjecture 1.
- **Mapping.**
  - `SimpleGraph (Fin N)` with `G ≠ ⊥`, i.e. at least one edge, so λ₁ > 0.
  - `lambda1` is the sSup of `xᵀAx` over unit vectors.
  - `F` is the NIMFA vector field.
  - The hypotheses are the initial value `v 0 = 1` and the ODE on [0,∞). The conclusion is the bound for t ≥ 0.
- **Choices.**
  - The first inequality of Conjecture 1 (general τ ≤ τ_c and V(0)) is not included, since the problem file says it
    follows from monotonicity.
  - Disconnected graphs are allowed, matching "every graph".

### 8. oncolytic-virotherapy-abernathy-conjecture (confidence: moderate)
- **Informal.** AAS 2020 conjecture (a): for N₀ < N < δ_V, every solution with U(0) > 0 converges to P*.
- **Mapping.**
  - The parameters are exact decimals.
  - `F` is the vector field and `J` its Jacobian, which I checked entry by entry.
  - `a x i` is the coefficient of λ^i in `Matrix.charpoly (J x)`, which is monic of degree 4, so `a x 3` is the
    problem's a₃, and so on.
  - `H = a₃a₂a₁ - a₁² - a₃²a₀`.
  - N₀ is given by `IsLeast {N ∈ (0, δ_V) | ∃ positive equilibrium x with H x = 0}`.
- **Doubt.**
  - Only part (a) is stated. The problem allows proving or disproving (a) or (b); a disproof of (a) is a proof of
    the negation.
  - Encoding N₀ through `IsLeast` makes the statement vacuous if the set has no least element. The curator's
    numerics found a single sign change near 8.19·10⁻⁴, so this should be fine, but the reviewer may prefer to pin
    N₀ by interval bounds.
  - Only convergence is required (no stability), matching the problem's "every solution … converges to P*".

### 9. persistent-phylogeny-1-dollo-complexity (confidence: low-moderate; marked doubt)
- **Informal.** Is 1-Dollo phylogeny decidable in polynomial time, or is it NP-complete?
- **Mapping.**
  - `Dollo1 B`: there is a rooted tree, with nodes `Fin (m+1)`, root 0 and `parent i < i`, labelled by {0,1}^n
    with an all-zero root, in which each character is gained exactly once and lost at most once, and every row
    labels some node.
  - `InP` is a polytime TM2 decider on an explicit encoding of matrices.
  - `InNP` is a polytime verifier with polynomial-length certificates.
  - `NPHard` is a polytime many-one reduction from 3-SAT, with lists of at most 3-literal clauses and unary
    variable indices.
  - The statement is `InP ∨ (InNP ∧ NPHard)`. This is not a tautology, because a problem in NP can be neither if
    P ≠ NP.
- **Doubt.**
  - Mathlib's polytime machinery (`Turing.TM2ComputableInPolyTime`) is rudimentary. Proving either side will
    require building TM constructions, so the statement may be harder to use than intended.
  - The encodings are my choices, though any reasonable encoding is polytime-equivalent.
  - Rows may label internal nodes, and extra nodes are allowed. This is equivalent for the decision version, since a
    pendant leaf with the same label can always be added.
  - Unary variable indices in 3-SAT keep it NP-hard (variables can be renamed).

### 10. prion-general-incidence-global-stability (confidence: high)
- **Informal.** In the region not covered by Gabriel, p < 1 or δ < μ, with R₀ > 1, the endemic equilibrium
  (V∞, 1, Q∞) is GAS on V, W, Q > 0.
- **Mapping.**
  - `Params` holds all parameters positive and p ≥ 0. The vector field is as printed, with
    `W^{kp}` = `W ^ (k*p)` (rpow).
  - `Vinf` and `Qinf` use the printed closed forms. I checked by hand that they solve the equilibrium equations.
  - GAS is stated as in the conventions above.
- **Choices.** ω > 0 and M_p > 0 are taken as positive constants. The case ω = 0 makes p irrelevant and is not
  required by the problem.

### 11. random-edge-auso-semismooth-fitness-landscape (confidence: moderate-high)
- **Informal.** Improve either bound `2^{Ω(√(n log n))} ≤ E(n) ≤ O(1.8^n)`.
- **Mapping.**
  - Cube vertices are `Fin n → Bool`, with `flip`.
  - An orientation is the predicate `out v i` with antisymmetry along each edge.
  - USO means every face has exactly one sink; acyclic means no `TransGen` cycle.
  - The expected Random-Edge time `h` is characterised by `h = 0` at the sink and
    `h v = 1 + average of h over out-neighbours`. The solution is unique on acyclic orientations, so quantifying
    over all solutions is faithful.
  - The statement is (i) `∃ c < 1.8, ∃ C, h v ≤ C c^n` for all AUSOs, or (ii) `∃ α > 1/2, a > 0`, eventually some
    AUSO and vertex with `h v ≥ 2^{a n^α}`.
- **Choices.**
  - Formalizing "improve either bound" this way follows the verify_note.
  - The question "decide whether E(n) = 2^{o(n)}" is not stated.

### 12. ross-macdonald-waning-immunity-global-stability (confidence: moderate-high)
- **Informal.** For all parameters with r₂ > 0 and R₀ > 1, the endemic equilibrium E* is GAS in the interior of the
  feasible region.
- **Mapping.**
  - The 5-D vector field is as printed, with δ ≥ 0.
  - `R0sq` is the next-generation R₀², which I recomputed. R₀ > 1 iff R₀² > 1, so the convention does not matter.
  - The statement asserts `∃ E` positive equilibrium with GAS for all initial states in the open positive orthant.
- **Choice / doubt.** "Interior of the feasible region" is taken as the open positive orthant. Every positive
  solution enters the bounded feasible region, so the two should be equivalent, but the reviewer should confirm.
  The `δ = 0` first target is a special case.

### 13. smoluchowski-self-similar-uniqueness (confidence: moderate-low; marked doubt)
- **Informal.** The concrete first target: uniqueness of the mass-conserving self-similar profile of given mass for
  `K₁ = x^½y^-½ + x^-½y^½` or `K₂ = (xy)^¼`.
- **Mapping.**
  - The weak profile equation is `∫ (xφ' - φ) g = ½ ∫∫ K g g [φ(x+y) - φ(x) - φ(y)]` for all `φ ∈ C¹_c((0,∞))`.
    I derived it from `f = s^{-2} g(x/s)` with `s' = s^λ`.
  - A profile also requires `g ≥ 0`, measurability and `∫ x g = M`, plus an integrability class, which is the
    weight `w`.
  - Uniqueness is a.e. equality on (0,∞). The statement is the disjunction over the two kernels.
- **Doubt.**
  - The general question ("beyond perturbative regimes") is not one formal statement.
  - The class for K₁ adds `∫ x^½ g < ∞`, which the weak form needs near 0. Literature classes may differ, e.g. by
    measure-valued profiles or other moment conditions.
  - The Lean double integral is 0 when its integrand is not integrable. The class is chosen so the integrand is
    integrable, which should be re-checked.
  - The time normalisation `s' = s^λ` must match the literature's (constant factors change only scaling).
