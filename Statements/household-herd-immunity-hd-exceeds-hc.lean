import Mathlib

/-!
# h̃_D > h_C in the SIR households model for every common household size n ≥ 4
# (Ball–Critcher–Neal–Sirl 2023, Conjecture after Theorem 4.11, labelled 4.12 in the problem file)

DRAFT for human review (agent J, 10 Dec 2026). Definitions follow J. Math. Biol. 87:83 (2023): eq. (2.1)–(2.2)
(`R_*`, `μ_n`, `β_k`), Sect. 2.3 (`μ̃_n(λ_L, π)`, eq. (2.4) for `z`, eq. (2.5) for the household final-size law
`P_{n,v}`), eq. (3.1) (`R̂_U`, `h_C`), Sect. 3.2.2 (`κ̂`, `h̃_D`), Theorem 4.11 and the conjecture that it holds for
every common household size `n > 1` (proved for `n = 2, 3`).

Infectious period `T_I`: a probability law `ν` on `[0, ∞)` with finite mean `E[T_I] > 0`, `φ(θ) = E[e^{-θ T_I}]`.
Common household size `n`, so `α̃_n = 1`. Write `L = λ_G E[T_I]`.
* `β_k` (k ≥ 1): `Σ_{i=1}^k C(k,i) β_i φ(iλ_L)^{k-i} = k`.
* `μ_m = m - Σ_{k=1}^{m-1} C(m-1,k) β_k φ(kλ_L)^{m-k}` (so `μ_0 = 0`); `R_* = μ_n L`.
* `μ̃_n(π) = n - Σ_{k=1}^n C(n,k) φ(kλ_L)^{n-k} π^k β_k`.
* First epidemic with global rate `κ λ_G`: final fraction `z > 0` with `z = μ̃_n(π)/n`, `π = exp(-κ L z)`.
* `P_v(π)` (v = 0..n): `Σ_{i=0}^v C(n-i, v-i) P_i / (φ((n-v)λ_L)^i π^{n-v}) = C(n,v)`.
* `R̂_DI = L Σ_v P_v(π) ((n-v)/n) μ_{n-v}` (threshold of the second epidemic, cf. the proof of Thm 4.11).
* `κ̂` = least `κ ∈ (R_*^{-1}, 1]` with `R̂_DI(κ) ≤ 1`; `h̃_D = z(κ̂)`.
* `R̂_U(c) = L Σ_v C(n,v) c^v (1-c)^{n-v} ((n-v)/n) μ_{n-v}`; `h_C ∈ (0,1)` with `R̂_U(h_C) = 1`.
The auxiliary sequences `β` and `P` are passed as functions satisfying their (triangular, uniquely solvable)
defining equations, which is equivalent to defining them recursively.
-/

namespace Bio.household_herd_immunity_hd_exceeds_hc

open MeasureTheory

theorem statement
    (n : ℕ) (hn : 4 ≤ n)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν0 : ν (Set.Iio 0) = 0)
    (hint : Integrable (fun x : ℝ => x) ν) (hmean : 0 < ∫ x, x ∂ν)
    (lamG lamL : ℝ) (hG : 0 < lamG) (hL : 0 < lamL)
    -- β_k
    (β : ℕ → ℝ)
    (hβ : ∀ k : ℕ, 1 ≤ k →
      ∑ i ∈ Finset.Icc 1 k, (k.choose i : ℝ) * β i *
        (∫ x, Real.exp (-(i * lamL) * x) ∂ν) ^ (k - i) = k)
    -- household final-size law P_v(π), for every escape probability π ∈ (0, 1)
    (P : ℝ → ℕ → ℝ)
    (hP : ∀ p : ℝ, 0 < p → p < 1 → ∀ v : ℕ, v ≤ n →
      ∑ i ∈ Finset.range (v + 1), ((n - i).choose (v - i) : ℝ) * P p i /
        ((∫ x, Real.exp (-((n - v : ℕ) * lamL) * x) ∂ν) ^ i * p ^ (n - v)) = (n.choose v : ℝ)) :
    let φ : ℝ → ℝ := fun θ => ∫ x, Real.exp (-θ * x) ∂ν
    let L : ℝ := lamG * ∫ x, x ∂ν
    let μ : ℕ → ℝ := fun m =>
      m - ∑ k ∈ Finset.Icc 1 (m - 1), ((m - 1).choose k : ℝ) * β k * φ (k * lamL) ^ (m - k)
    let μt : ℝ → ℝ := fun p =>
      n - ∑ k ∈ Finset.Icc 1 n, (n.choose k : ℝ) * φ (k * lamL) ^ (n - k) * p ^ k * β k
    let Rstar : ℝ := μ n * L
    -- z is the (positive) final fraction infected of the first epidemic with global rate κ λ_G
    let FirstSize : ℝ → ℝ → Prop := fun κ z => 0 < z ∧ z = μt (Real.exp (-κ * L * z)) / n
    let RDI : ℝ → ℝ → ℝ := fun κ z =>
      L * ∑ v ∈ Finset.range (n + 1), P (Real.exp (-κ * L * z)) v * ((n - v : ℕ) / (n : ℝ)) * μ (n - v)
    let RU : ℝ → ℝ := fun c =>
      L * ∑ v ∈ Finset.range (n + 1),
        (n.choose v : ℝ) * c ^ v * (1 - c) ^ (n - v) * ((n - v : ℕ) / (n : ℝ)) * μ (n - v)
    1 < Rstar →
      ∀ hC κhat : ℝ, (0 < hC ∧ hC < 1 ∧ RU hC = 1) →
        IsLeast {κ : ℝ | 1 / Rstar < κ ∧ κ ≤ 1 ∧ ∃ z, FirstSize κ z ∧ RDI κ z ≤ 1} κhat →
        ∀ z : ℝ, FirstSize κhat z → hC < z := by
  sorry

end Bio.household_herd_immunity_hd_exceeds_hc
