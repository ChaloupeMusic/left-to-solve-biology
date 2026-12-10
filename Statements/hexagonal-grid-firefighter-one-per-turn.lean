import Mathlib

/-!
# Hexagonal grid firefighter, one firefighter per turn (Messinger; GKP Conjecture 5)

DRAFT for human review (agent J, 10 Dec 2026). States the CONJECTURED (negative) direction, the one the problem
file assigns to Lean: the infinite hexagonal grid is NOT 1-containable. The positive direction is the certified track.

The hexagonal (honeycomb) grid is modelled as the brick-wall graph on `ℤ × ℤ`: `(x, y)` is adjacent to `(x ± 1, y)`,
and to `(x, y + 1)` when `x + y` is even, `(x, y - 1)` when `x + y` is odd. It is 3-regular and isomorphic to the
hexagonal tiling's graph.

The game is deterministic, so a defender strategy is just a sequence `p : ℕ → ℤ × ℤ` (`p t` is protected at turn
`t + 1`). Protecting a burning vertex is allowed in this model but has no effect (it is a wasted move), so quantifying
over all sequences is the same as quantifying over legal strategies.
-/

namespace Bio.hexagonal_grid_firefighter_one_per_turn

/-- Adjacency of the brick-wall model of the hexagonal grid. -/
def Adj (a b : ℤ × ℤ) : Prop :=
  (b.2 = a.2 ∧ (b.1 = a.1 + 1 ∨ b.1 = a.1 - 1)) ∨
  (b.1 = a.1 ∧ ((Even (a.1 + a.2) ∧ b.2 = a.2 + 1) ∨ (¬ Even (a.1 + a.2) ∧ b.2 = a.2 - 1)))

/-- State after `t` turns: (burning set, protected set). Turn `t + 1`: protect `p t`, then the fire spreads to every
unprotected neighbour of a burning vertex. -/
def state (p : ℕ → ℤ × ℤ) : ℕ → Set (ℤ × ℤ) × Set (ℤ × ℤ)
  | 0 => ({(0, 0)}, ∅)
  | t + 1 =>
    let B := (state p t).1
    let P := insert (p t) (state p t).2
    (B ∪ {w | w ∉ P ∧ ∃ b ∈ B, Adj b w}, P)

/-- The conjecture: for every defender strategy, the fire never stops spreading (at every turn some new vertex
burns). Containment would mean the burning set stops growing at some turn. -/
theorem statement : ∀ p : ℕ → ℤ × ℤ, ∀ t : ℕ, (state p (t + 1)).1 ≠ (state p t).1 := by
  sorry

end Bio.hexagonal_grid_firefighter_one_per_turn
