import Mathlib

/-!
# Uniqueness of mass-conserving self-similar profiles for Smoluchowski coagulation, non-solvable kernels

DRAFT for human review (agent J, 10 Dec 2026). The problem's general question ("beyond the known perturbative
regimes") is not a single formal statement; this file states its CONCRETE FIRST TARGET, as a disjunction (a proof
of either kernel solves it):
* `K₁(x,y) = x^{1/2} y^{-1/2} + x^{-1/2} y^{1/2}` (homogeneity 0), or
* `K₂(x,y) = (x y)^{1/4}` (homogeneity 1/2; the problem's "e.g. α = 1/4").

Self-similar solutions `f(t,x) = s(t)^{-2} g(x/s(t))` with `s' = s^λ` reduce the equation to
`-(2 g + x g') = C(g)`; its standard weak form, tested against `φ ∈ C¹_c((0,∞))`, is
`∫ (x φ'(x) - φ(x)) g(x) dx = ½ ∫∫ K(x,y) g(x) g(y) [φ(x+y) - φ(x) - φ(y)] dx dy`.
A mass-`M` profile is a measurable `g ≥ 0` on `(0,∞)` with `∫ x g = M` satisfying the weak form, in a class
where the weak form is well defined: `∫ x g < ∞` suffices for `K₂`; for the singular `K₁` the weak form needs
`∫ x^{1/2} g < ∞` near `0`, so the `K₁` class assumes `∫ (x^{1/2} + x) g < ∞` (see review note). Since `λ < 1`,
the mass fixes the scaling `g ↦ B^{1+λ} g(B ·)`, so "unique profile of given mass" is meaningful.
Uniqueness = any two profiles of the same mass agree almost everywhere on `(0,∞)`.
-/

namespace Bio.smoluchowski_self_similar_uniqueness

open MeasureTheory Set

/-- Weak mass-`M` self-similar profile for kernel `K`, in the class `∫ w g < ∞`. -/
def IsProfile (K : ℝ → ℝ → ℝ) (w : ℝ → ℝ) (M : ℝ) (g : ℝ → ℝ) : Prop :=
  Measurable g ∧ (∀ x, 0 < x → 0 ≤ g x) ∧
  IntegrableOn (fun x => w x * g x) (Ioi 0) ∧
  ∫ x in Ioi 0, x * g x = M ∧
  ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioi 0 →
    ∫ x in Ioi 0, (x * deriv φ x - φ x) * g x =
      (1 / 2) * ∫ x in Ioi 0, ∫ y in Ioi 0, K x y * g x * g y * (φ (x + y) - φ x - φ y)

noncomputable def K₁ (x y : ℝ) : ℝ := x ^ ((1 : ℝ) / 2) * y ^ (-(1 : ℝ) / 2) + x ^ (-(1 : ℝ) / 2) * y ^ ((1 : ℝ) / 2)

noncomputable def K₂ (x y : ℝ) : ℝ := (x * y) ^ ((1 : ℝ) / 4)

/-- Uniqueness of the profile of each mass, for kernel `K` in class `w`. -/
def Unique (K : ℝ → ℝ → ℝ) (w : ℝ → ℝ) : Prop :=
  ∀ M : ℝ, 0 < M → ∀ g₁ g₂ : ℝ → ℝ, IsProfile K w M g₁ → IsProfile K w M g₂ →
    g₁ =ᵐ[volume.restrict (Ioi 0)] g₂

theorem statement :
    Unique K₁ (fun x => x ^ ((1 : ℝ) / 2) + x) ∨ Unique K₂ (fun x => x) := by
  sorry

end Bio.smoluchowski_self_similar_uniqueness
