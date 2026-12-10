import Mathlib

/-!
# Bizzotto–Ball–Britton Conjecture 3.1 for k = 3, |A| = 3

DRAFT for human review (agent J, 10 Dec 2026). Source: A. Bizzotto, F. Ball, T. Britton, arXiv:2602.23885v2,
eq. (3) (final-size equations), (13) (`f_i = 1/(1 - τ_i) - r_i`), Theorem 3.5 (the bound `τ*`, via `λ*` solving
eq. (11)), Theorem 3.7 and Conjecture 3.1.

Types `Fin 3`, fractions `π_i > 0` summing to 1, row sums `r_i > 0`. Admissible set `M^DB_{π,r}`: nonnegative
`3 × 3` matrices with detailed balance `π_i m_ij = π_j m_ji` and row sums `Σ_j m_ij = r_i`. The final size `τ(M)`
is the greatest (componentwise) solution in `[0,1]^3` of `1 - τ_j = exp(-Σ_i π_i τ_i m_ij / π_j)`, and
`τ̄ = Σ π_i τ_i`.

First target of the problem file (`k = 3`, `|A| = 3`, so `M^DB(A) = M^DB` and condition (ii) is vacuous):
if `M` is THE maximiser of `τ̄` over `M^DB_{π,r}` (read as: the unique maximiser, the paper writes
`M = argmax`) and lies in the (relative = intrinsic) interior of `M^DB_{π,r}`, then there is `c > 0` with
`τ_i > 0` and `1/(1 - τ_i) - r_i = c` for all `i`, and `τ̄ = τ*`, where
`τ* = Σ π_i [1 - λ*/(1 + λ* r_i)]_+` and `λ* > 0` is the (unique) positive root of
`Σ π_i [log((1 + λ r_i)/λ)]_+ = Σ r_i π_i [1 - λ/(1 + λ r_i)]_+`.
-/

namespace Bio.multitype_final_size_detailed_balance_k3

open Matrix

/-- The admissible set `M^DB_{π,r}`. -/
def Adm (π r : Fin 3 → ℝ) : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
  {M | (∀ i j, 0 ≤ M i j) ∧ (∀ i j, π i * M i j = π j * M j i) ∧ ∀ i, ∑ j, M i j = r i}

/-- `τ` solves the final-size equations for `M`. -/
def SolvesFS (π : Fin 3 → ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) (τ : Fin 3 → ℝ) : Prop :=
  (∀ j, 0 ≤ τ j ∧ τ j ≤ 1) ∧ ∀ j, 1 - τ j = Real.exp (-(∑ i, π i * τ i * M i j / π j))

/-- `τ` is the final size: the greatest solution. -/
def IsFinalSize (π : Fin 3 → ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) (τ : Fin 3 → ℝ) : Prop :=
  SolvesFS π M τ ∧ ∀ σ, SolvesFS π M σ → ∀ j, σ j ≤ τ j

/-- Equation (11) of the paper. -/
def Eq11 (π r : Fin 3 → ℝ) (lam : ℝ) : Prop :=
  ∑ i, π i * max 0 (Real.log ((1 + lam * r i) / lam)) = ∑ i, r i * π i * max 0 (1 - lam / (1 + lam * r i))

/-- `τ*` of Theorem 3.5 for a given `λ*`. -/
noncomputable def tauStar (π r : Fin 3 → ℝ) (lam : ℝ) : ℝ :=
  ∑ i, π i * max 0 (1 - lam / (1 + lam * r i))

theorem statement (π r : Fin 3 → ℝ) (hπ : ∀ i, 0 < π i) (hπ1 : ∑ i, π i = 1) (hr : ∀ i, 0 < r i)
    (M : Matrix (Fin 3) (Fin 3) ℝ) (hMint : M ∈ intrinsicInterior ℝ (Adm π r))
    (τ : Fin 3 → ℝ) (hτ : IsFinalSize π M τ)
    (hargmax : ∀ M' ∈ Adm π r, M' ≠ M → ∀ τ', IsFinalSize π M' τ' → ∑ i, π i * τ' i < ∑ i, π i * τ i) :
    ∃ c : ℝ, 0 < c ∧ (∀ i, 0 < τ i ∧ 1 / (1 - τ i) - r i = c) ∧
      ∀ lam : ℝ, 0 < lam → Eq11 π r lam → ∑ i, π i * τ i = tauStar π r lam := by
  sorry

end Bio.multitype_final_size_detailed_balance_k3
