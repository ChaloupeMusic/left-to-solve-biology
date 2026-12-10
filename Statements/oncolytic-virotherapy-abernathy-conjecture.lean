import Mathlib

/-!
# Abernathy–Abernathy–Stevens (2020) oncolytic virotherapy conjecture, part (a)

DRAFT for human review (agent J, 10 Dec 2026). The problem asks to prove or disprove (a) or (b); this file states
part (a), the Lean "full version" of the verify_note. (Part (b), the attracting periodic orbit for `N < N₀`, is NOT
stated here.)

System on `ℝ⁴_{≥0}`, `x = (U, I, E, V)`:
  `U' = U(1 - I - U) - UV - UE`, `I' = UV - γ I E - δ_I I`, `E' = c I - δ_E E`, `V' = N + α δ_I I - δ_V V`
with `γ = 1`, `δ_I = 3.22581`, `c = 13579.6`, `δ_E = 1.12903`, `α = 30.1451`, `δ_V = 7.41935` (exact decimals).
For `0 < N < δ_V` a positive equilibrium `P*` exists and is unique (AAS 2020). `a₃, a₂, a₁, a₀` are the coefficients
of the characteristic polynomial `λ⁴ + a₃λ³ + a₂λ² + a₁λ + a₀` of the Jacobian at `P*`; `N₀ ≈ 8.19·10⁻⁴` is the
smallest positive `N` at which `a₃a₂a₁ = a₁² + a₃²a₀`.

(a): for `N₀ < N < δ_V`, every solution with `U(0) > 0` (other coordinates `≥ 0`) converges to `P*`.
-/

namespace Bio.oncolytic_virotherapy_abernathy_conjecture

noncomputable section

def γ : ℝ := 1
def δI : ℝ := 3.22581
def c : ℝ := 13579.6
def δE : ℝ := 1.12903
def α : ℝ := 30.1451
def δV : ℝ := 7.41935

/-- The vector field, `x = ![U, I, E, V]`. -/
def F (N : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![x 0 * (1 - x 1 - x 0) - x 0 * x 3 - x 0 * x 2,
    x 0 * x 3 - γ * x 1 * x 2 - δI * x 1,
    c * x 1 - δE * x 2,
    N + α * δI * x 1 - δV * x 3]

/-- Jacobian of `F N` at `x` (independent of `N`). -/
def J (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1 - x 1 - 2 * x 0 - x 3 - x 2, -x 0, -x 0, -x 0;
     x 3, -γ * x 2 - δI, -γ * x 1, x 0;
     0, c, -δE, 0;
     0, α * δI, 0, -δV]

/-- `a i` = coefficient of `λ^i` in the (monic) characteristic polynomial of `J x`. -/
def a (x : Fin 4 → ℝ) (i : ℕ) : ℝ := (J x).charpoly.coeff i

/-- The Routh–Hurwitz quantity whose zero is the Hopf threshold. -/
def H (x : Fin 4 → ℝ) : ℝ := a x 3 * a x 2 * a x 1 - (a x 1 ^ 2 + a x 3 ^ 2 * a x 0)

/-- `x` is a positive equilibrium for infusion rate `N`. -/
def IsPosEq (N : ℝ) (x : Fin 4 → ℝ) : Prop := (∀ i, 0 < x i) ∧ F N x = 0

def IsSolution (N : ℝ) (x : ℝ → Fin 4 → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt x (F N (x t)) (Set.Ici t) t

end

/-- Part (a). `N₀` is characterised as the least `N ∈ (0, δ_V)` at which the Routh–Hurwitz quantity vanishes at a
positive equilibrium. -/
theorem statement (N₀ : ℝ)
    (hN₀ : IsLeast {N : ℝ | 0 < N ∧ N < δV ∧ ∃ x, IsPosEq N x ∧ H x = 0} N₀) :
    ∀ N : ℝ, N₀ < N → N < δV →
      ∃ P : Fin 4 → ℝ, IsPosEq N P ∧
        ∀ x : ℝ → Fin 4 → ℝ, IsSolution N x → 0 < x 0 0 → (∀ i, 0 ≤ x 0 i) →
          Filter.Tendsto x Filter.atTop (nhds P) := by
  sorry

end Bio.oncolytic_virotherapy_abernathy_conjecture
