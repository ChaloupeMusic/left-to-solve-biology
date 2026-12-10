import Mathlib

/-!
# NIMFA SIS at threshold: y(t) ≤ 1/(1+t) for every graph (Persoons–Sensi–Prasse–Van Mieghem, Conjecture 1)

DRAFT for human review (agent J, 10 Dec 2026). The content of the conjecture named in the problem ("the second
inequality"): for every finite simple graph `G` with at least one edge, at `τ = 1/λ₁(A)` and from the all-infected
state `v(0) = (1, …, 1)`, the NIMFA solution satisfies `y(t) = (1/N) Σ_i v_i(t) ≤ 1/(1 + t)` for all `t ≥ 0`.

`λ₁(A)` is the largest eigenvalue of the (symmetric) adjacency matrix, written as the maximum of the Rayleigh quotient
`sSup {xᵀ A x | xᵀ x = 1}`. The ODE is `v_i' = -v_i + τ (1 - v_i) Σ_j a_ij v_j`. Solutions are functions
`ℝ → (Fin N → ℝ)` with right derivatives on `[0, ∞)`; the solution from `v(0) = 1` exists for all `t ≥ 0`
(it stays in `[0,1]^N`) and is unique, so quantifying over solutions is faithful.
-/

namespace Bio.nimfa_sis_decay_complete_graph_bound

open Matrix

/-- Largest adjacency eigenvalue, as the maximum Rayleigh quotient. -/
noncomputable def lambda1 {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] : ℝ :=
  sSup {r : ℝ | ∃ x : Fin N → ℝ, x ⬝ᵥ x = 1 ∧ r = x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x)}

/-- The NIMFA vector field with infection rate `τ` (curing rate 1). -/
noncomputable def F {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (τ : ℝ) (v : Fin N → ℝ) :
    Fin N → ℝ :=
  fun i => -v i + τ * (1 - v i) * ∑ j, G.adjMatrix ℝ i j * v j

theorem statement (N : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (hE : G ≠ ⊥)
    (v : ℝ → Fin N → ℝ) (h0 : v 0 = fun _ => 1)
    (hsol : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt v (F G (1 / lambda1 G) (v t)) (Set.Ici t) t) :
    ∀ t : ℝ, 0 ≤ t → (1 / (N : ℝ)) * ∑ i, v t i ≤ 1 / (1 + t) := by
  sorry

end Bio.nimfa_sis_decay_complete_graph_bound
