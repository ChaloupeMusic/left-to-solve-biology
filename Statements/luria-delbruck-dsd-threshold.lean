import Mathlib

/-!
# Critical values γ_i for the mode of ψ_γ(n) = n (n^{-γ} - (n+1)^{-γ}) (Pakes 2022)

DRAFT for human review (agent J, 10 Dec 2026). Main target of the problem file: there is a sequence `γ_i` such that
(1) for each `i`, `γ_i` is the unique `γ > 0` with `ψ_γ(i+1) = ψ_γ(i+2)`;
(2) `γ_i` is strictly decreasing and tends to `0`;
(3) for `γ_{i+1} < γ < γ_i`, the sequence `(ψ_γ(n))_{n ≥ 1}` is unimodal with its maximum at `n = i + 2`: strictly
    increasing on `1 ≤ n ≤ i + 2` and nonincreasing for `n ≥ i + 2`.
-/

namespace Bio.luria_delbruck_dsd_threshold

/-- `ψ_γ(x) = x (x^{-γ} - (x+1)^{-γ})`. -/
noncomputable def ψ (γ x : ℝ) : ℝ := x * (x ^ (-γ) - (x + 1) ^ (-γ))

theorem statement :
    ∃ g : ℕ → ℝ,
      (∀ i : ℕ, 0 < g i ∧ ψ (g i) (i + 1) = ψ (g i) (i + 2) ∧
        ∀ γ : ℝ, 0 < γ → ψ γ (i + 1) = ψ γ (i + 2) → γ = g i) ∧
      StrictAnti g ∧
      Filter.Tendsto g Filter.atTop (nhds 0) ∧
      (∀ i : ℕ, ∀ γ : ℝ, g (i + 1) < γ → γ < g i →
        (∀ n : ℕ, 1 ≤ n → n < i + 2 → ψ γ n < ψ γ (n + 1)) ∧
        (∀ n : ℕ, i + 2 ≤ n → ψ γ (n + 1) ≤ ψ γ n)) := by
  sorry

end Bio.luria_delbruck_dsd_threshold
