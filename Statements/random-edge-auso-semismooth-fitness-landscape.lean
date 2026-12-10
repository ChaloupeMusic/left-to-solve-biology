import Mathlib

/-!
# Random-Edge on acyclic unique sink orientations (semismooth fitness landscapes)

DRAFT for human review (agent J, 10 Dec 2026). The problem asks to improve either known bound
`2^{Ω(√(n log n))} ≤ E(n) ≤ O(1.8^n)`. Following the problem's verify_note, the statement is the disjunction of
(i) an upper bound `E(n) ≤ C · c^n` for all `n`, with some `c < 1.8`, and
(ii) a lower bound `E(n) ≥ 2^{a · n^α}` for all large `n`, with some `α > 1/2` and `a > 0`
(either beats the known bound; `n^α` with `α > 1/2` eventually exceeds any `√(n log n)` multiple).
The sub-question "is E(n) = 2^{o(n)}?" is NOT part of this statement.

Vertices of the `n`-cube are `Fin n → Bool`; `flip v i` is the neighbour of `v` in direction `i`. An orientation is a
predicate `out v i` (the edge `{v, flip v i}` is directed away from `v`) with `out (flip v i) i ↔ ¬ out v i`.
It is a USO if every face (subcube) has exactly one sink (a vertex with no outgoing edge inside the face), and acyclic
if the directed graph has no cycle. Random-Edge moves to a uniformly random out-neighbour; its expected number of steps
`h v` to reach the sink is characterised by `h v = 0` at the sink and `h v = 1 + mean of h over out-neighbours`
(for an acyclic orientation this system has exactly one solution).
-/

namespace Bio.random_edge_auso_semismooth_fitness_landscape

variable {n : ℕ}

/-- Neighbour of `v` in direction `i`. -/
def flip (v : Fin n → Bool) (i : Fin n) : Fin n → Bool := Function.update v i (!v i)

/-- An orientation of the `n`-cube. -/
def IsOrientation (out : (Fin n → Bool) → Fin n → Prop) : Prop :=
  ∀ v i, out (flip v i) i ↔ ¬ out v i

/-- Unique sink orientation: every face `{w | ∀ i ∉ S, w i = u i}` has exactly one sink. -/
def IsUSO (out : (Fin n → Bool) → Fin n → Prop) : Prop :=
  ∀ (S : Finset (Fin n)) (u : Fin n → Bool),
    ∃! w : Fin n → Bool, (∀ i, i ∉ S → w i = u i) ∧ ∀ i ∈ S, ¬ out w i

/-- One directed step `v → flip v i`. -/
def Step (out : (Fin n → Bool) → Fin n → Prop) (v w : Fin n → Bool) : Prop :=
  ∃ i, out v i ∧ w = flip v i

/-- Acyclic: no directed cycle. -/
def IsAcyclic (out : (Fin n → Bool) → Fin n → Prop) : Prop :=
  ∀ v, ¬ Relation.TransGen (Step out) v v

def IsAUSO (out : (Fin n → Bool) → Fin n → Prop) : Prop :=
  IsOrientation out ∧ IsUSO out ∧ IsAcyclic out

/-- `h` is the expected number of Random-Edge steps to the sink. -/
def IsHittingTime (out : (Fin n → Bool) → Fin n → Prop) [∀ v i, Decidable (out v i)]
    (h : (Fin n → Bool) → ℝ) : Prop :=
  ∀ v, let O := Finset.univ.filter (fun i => out v i)
    (O = ∅ → h v = 0) ∧
    (O ≠ ∅ → h v = 1 + (∑ i ∈ O, h (flip v i)) / (O.card : ℝ))

theorem statement :
    (∃ c : ℝ, c < 1.8 ∧ ∃ C : ℝ, ∀ (n : ℕ) (out : (Fin n → Bool) → Fin n → Prop)
        [∀ v i, Decidable (out v i)] (h : (Fin n → Bool) → ℝ),
        IsAUSO out → IsHittingTime out h → ∀ v, h v ≤ C * c ^ n) ∨
    (∃ α : ℝ, 1 / 2 < α ∧ ∃ a : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in Filter.atTop,
        ∃ (out : (Fin n → Bool) → Fin n → Prop) (_ : ∀ v i, Decidable (out v i)), IsAUSO out ∧
          ∃ v, ∀ h : (Fin n → Bool) → ℝ, IsHittingTime out h →
            (2 : ℝ) ^ (a * (n : ℝ) ^ α) ≤ h v) := by
  sorry

end Bio.random_edge_auso_semismooth_fitness_landscape
