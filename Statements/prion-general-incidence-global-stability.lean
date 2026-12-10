import Mathlib

/-!
# Global stability of the endemic state of the reduced prion model with saturating incidence (Gabriel 2015)

DRAFT for human review (agent J, 10 Dec 2026). With `k = 1/γ`, `p ≥ 0`, `f(I) = τ / (1 + ω M_p I)`:
  `V' = λ - V (δ + f(W^{kp} Q) W^k Q)`, `W' = γ W (f(W^{kp} Q) V - μ W)`, `Q' = μ Q (W - 1)` on `V, W, Q > 0`.
For `R_0 = λτ/(δμ) > 1` the endemic equilibrium is `(V_∞, 1, Q_∞)`,
`V_∞ = (μ + λ ω M_p)/(τ + δ ω M_p)`, `Q_∞ = (R_0 - 1)/(τ/δ + ω M_p)` (checked by hand: it is an equilibrium).
Statement: it is globally asymptotically stable on the open positive octant in the open region `p < 1` or `δ < μ`
(Gabriel proved `p ≥ 1 ∧ δ ≥ μ`). A periodic orbit for some parameters would refute it.

GAS = Lyapunov stability + attractivity of every solution starting in the positive octant. Solutions are functions on
`[0, ∞)` with right derivatives given by the vector field (forward completeness of positive solutions is part of the
standard theory of this system and is assumed by quantifying over global solutions; see the review note).
-/

namespace Bio.prion_general_incidence_global_stability

/-- Parameters `lam` = λ, `del` = δ, `tau` = τ, `mu` = μ, `gam` = γ, `om` = ω, `Mp` = M_p, `p`. -/
structure Params where
  lam : ℝ
  del : ℝ
  tau : ℝ
  mu : ℝ
  gam : ℝ
  om : ℝ
  Mp : ℝ
  p : ℝ

namespace Params

def Admissible (P : Params) : Prop :=
  0 < P.lam ∧ 0 < P.del ∧ 0 < P.tau ∧ 0 < P.mu ∧ 0 < P.gam ∧ 0 < P.om ∧ 0 < P.Mp ∧ 0 ≤ P.p

noncomputable def k (P : Params) : ℝ := 1 / P.gam

noncomputable def f (P : Params) (I : ℝ) : ℝ := P.tau / (1 + P.om * P.Mp * I)

noncomputable def R0 (P : Params) : ℝ := P.lam * P.tau / (P.del * P.mu)

noncomputable def Vinf (P : Params) : ℝ := (P.mu + P.lam * P.om * P.Mp) / (P.tau + P.del * P.om * P.Mp)

noncomputable def Qinf (P : Params) : ℝ := (P.R0 - 1) / (P.tau / P.del + P.om * P.Mp)

/-- The vector field. -/
noncomputable def dV (P : Params) (V W Q : ℝ) : ℝ :=
  P.lam - V * (P.del + P.f (W ^ (P.k * P.p) * Q) * W ^ P.k * Q)

noncomputable def dW (P : Params) (V W Q : ℝ) : ℝ :=
  P.gam * W * (P.f (W ^ (P.k * P.p) * Q) * V - P.mu * W)

noncomputable def dQ (P : Params) (_V W Q : ℝ) : ℝ := P.mu * Q * (W - 1)

/-- A forward solution on `[0, ∞)`. -/
def IsSolution (P : Params) (V W Q : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    HasDerivWithinAt V (P.dV (V t) (W t) (Q t)) (Set.Ici t) t ∧
    HasDerivWithinAt W (P.dW (V t) (W t) (Q t)) (Set.Ici t) t ∧
    HasDerivWithinAt Q (P.dQ (V t) (W t) (Q t)) (Set.Ici t) t

end Params

open Params

theorem statement (P : Params) (hP : P.Admissible) (hR : 1 < P.R0) (hopen : P.p < 1 ∨ P.del < P.mu) :
    -- Lyapunov stability
    (∀ ε > 0, ∃ η > 0, ∀ V W Q : ℝ → ℝ, P.IsSolution V W Q →
        0 < V 0 → 0 < W 0 → 0 < Q 0 →
        |V 0 - P.Vinf| < η → |W 0 - 1| < η → |Q 0 - P.Qinf| < η →
        ∀ t : ℝ, 0 ≤ t → |V t - P.Vinf| < ε ∧ |W t - 1| < ε ∧ |Q t - P.Qinf| < ε) ∧
    -- global attractivity on the positive octant
    (∀ V W Q : ℝ → ℝ, P.IsSolution V W Q → 0 < V 0 → 0 < W 0 → 0 < Q 0 →
        Filter.Tendsto V Filter.atTop (nhds P.Vinf) ∧
        Filter.Tendsto W Filter.atTop (nhds 1) ∧
        Filter.Tendsto Q Filter.atTop (nhds P.Qinf)) := by
  sorry

end Bio.prion_general_incidence_global_stability
