import Mathlib

/-!
# Global stability of the glucose–insulin single-delay model (SDM) at the fitted parameters of subjects 7 and 27

DRAFT for human review (agent J, 10 Dec 2026).
  `G'(t) = b - e G(t) - a G(t) I(t)`, `I'(t) = d f(G(t - τ)) - c I(t)`, `f(x) = x^γ / (α^γ + x^γ)`.
Phase space: a continuous positive history `G` on `[-τ, 0]` and `I(0) > 0` (the `I` equation has no delay, so only
`I(0)` matters). The main question (not the stretch goal): at the two fitted parameter sets (exact decimals as
printed in the problem), the unique positive equilibrium `(G_b, I_b)` is globally asymptotically stable for positive
continuous initial histories.

GAS = (Lyapunov stability in the sup norm of the history) + (every solution with positive history converges).
A solution is a pair of functions on `ℝ` with `G` continuous on `[-τ, ∞)`, and right derivatives on `[0, ∞)`
given by the equations. Equilibria are characterised by the algebraic equations; uniqueness of the positive one
is known (stated in the problem) and is implied by the attractivity clause.
-/

namespace Bio.glucose_insulin_sdm_global_stability

structure Params where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  α : ℝ
  γ : ℝ
  τ : ℝ

namespace Params

noncomputable def f (P : Params) (x : ℝ) : ℝ := x ^ P.γ / (P.α ^ P.γ + x ^ P.γ)

/-- `(Gb, Ib)` is a positive equilibrium. -/
def IsPosEq (P : Params) (Gb Ib : ℝ) : Prop :=
  0 < Gb ∧ 0 < Ib ∧ P.b - P.e * Gb - P.a * Gb * Ib = 0 ∧ P.d * P.f Gb - P.c * Ib = 0

/-- A solution with positive continuous initial history. -/
def IsSolution (P : Params) (G I : ℝ → ℝ) : Prop :=
  ContinuousOn G (Set.Ici (-P.τ)) ∧ (∀ s ∈ Set.Icc (-P.τ) 0, 0 < G s) ∧ 0 < I 0 ∧
  ∀ t : ℝ, 0 ≤ t →
    HasDerivWithinAt G (P.b - P.e * G t - P.a * G t * I t) (Set.Ici t) t ∧
    HasDerivWithinAt I (P.d * P.f (G (t - P.τ)) - P.c * I t) (Set.Ici t) t

/-- Global asymptotic stability of `(Gb, Ib)`. -/
def GAS (P : Params) (Gb Ib : ℝ) : Prop :=
  (∀ ε > 0, ∃ η > 0, ∀ G I : ℝ → ℝ, P.IsSolution G I →
      (∀ s ∈ Set.Icc (-P.τ) 0, |G s - Gb| < η) → |I 0 - Ib| < η →
      ∀ t : ℝ, 0 ≤ t → |G t - Gb| < ε ∧ |I t - Ib| < ε) ∧
  (∀ G I : ℝ → ℝ, P.IsSolution G I →
      Filter.Tendsto G Filter.atTop (nhds Gb) ∧ Filter.Tendsto I Filter.atTop (nhds Ib))

end Params

/-- Subject 7 of Li et al. (2012). -/
def subject7 : Params :=
  { a := 0.000369212, b := 1.24217, c := 0.18146, d := 18.9992, e := 1.0081e-6,
    α := 102.628, γ := 3.31137, τ := 10.1688 }

/-- Subject 27 of Li et al. (2012). -/
def subject27 : Params :=
  { a := 6.37576e-5, b := 0.246901, c := 0.09, d := 32.3333, e := 5e-5,
    α := 160, γ := 3.2, τ := 21.25 }

theorem statement :
    (∃ Gb Ib, subject7.IsPosEq Gb Ib ∧ subject7.GAS Gb Ib) ∧
    (∃ Gb Ib, subject27.IsPosEq Gb Ib ∧ subject27.GAS Gb Ib) := by
  sorry

end Bio.glucose_insulin_sdm_global_stability
