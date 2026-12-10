import Mathlib

/-!
# GAS of the endemic equilibrium of the Ross–Macdonald SIRS–SI model with waning immunity (r₂ > 0)

DRAFT for human review (agent J, 10 Dec 2026).
  `S_h' = Λ_h - β_v I_v S_h - μ_h S_h + r₂ R_h`
  `I_h' = β_v I_v S_h - (μ_h + δ + r₁) I_h`
  `R_h' = r₁ I_h - (r₂ + μ_h) R_h`
  `S_v' = Λ_v - β_h S_v I_h - μ_v S_v`
  `I_v' = β_h S_v I_h - μ_v I_v`
all parameters positive, `δ ≥ 0`. `R_0^2 = (β_v Λ_h / (μ_h (μ_h + δ + r₁))) · (β_h Λ_v / μ_v^2)` (next-generation
matrix at the disease-free state; `R_0 > 1 ↔ R_0^2 > 1`, so the convention does not matter).
Statement: when `R_0 > 1` and `r₂ > 0`, there is an equilibrium `E*` with all coordinates positive which is
globally asymptotically stable for initial states with all five coordinates positive ("interior of the feasible
region"; see review note). Uniqueness of `E*` is known (Djaoue et al., Thm 7) and implied by global attractivity.
-/

namespace Bio.ross_macdonald_waning_immunity_global_stability

structure Params where
  Lh : ℝ
  Lv : ℝ
  bv : ℝ
  bh : ℝ
  muh : ℝ
  muv : ℝ
  del : ℝ
  r1 : ℝ
  r2 : ℝ

namespace Params

def Admissible (P : Params) : Prop :=
  0 < P.Lh ∧ 0 < P.Lv ∧ 0 < P.bv ∧ 0 < P.bh ∧ 0 < P.muh ∧ 0 < P.muv ∧ 0 ≤ P.del ∧ 0 < P.r1 ∧ 0 < P.r2

noncomputable def R0sq (P : Params) : ℝ :=
  (P.bv * P.Lh / (P.muh * (P.muh + P.del + P.r1))) * (P.bh * P.Lv / P.muv ^ 2)

/-- The vector field on `x = (S_h, I_h, R_h, S_v, I_v)`. -/
def F (P : Params) (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![P.Lh - P.bv * x 4 * x 0 - P.muh * x 0 + P.r2 * x 2,
    P.bv * x 4 * x 0 - (P.muh + P.del + P.r1) * x 1,
    P.r1 * x 1 - (P.r2 + P.muh) * x 2,
    P.Lv - P.bh * x 3 * x 1 - P.muv * x 3,
    P.bh * x 3 * x 1 - P.muv * x 4]

def IsSolution (P : Params) (x : ℝ → Fin 5 → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt x (P.F (x t)) (Set.Ici t) t

end Params

open Params

theorem statement (P : Params) (hP : P.Admissible) (hR : 1 < P.R0sq) :
    ∃ E : Fin 5 → ℝ, (∀ i, 0 < E i) ∧ P.F E = 0 ∧
      (∀ ε > 0, ∃ η > 0, ∀ x : ℝ → Fin 5 → ℝ, P.IsSolution x → (∀ i, 0 < x 0 i) →
          (∀ i, |x 0 i - E i| < η) → ∀ t : ℝ, 0 ≤ t → ∀ i, |x t i - E i| < ε) ∧
      (∀ x : ℝ → Fin 5 → ℝ, P.IsSolution x → (∀ i, 0 < x 0 i) →
          Filter.Tendsto x Filter.atTop (nhds E)) := by
  sorry

end Bio.ross_macdonald_waning_immunity_global_stability
