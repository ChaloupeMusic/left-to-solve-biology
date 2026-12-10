import Mathlib

/-!
Formal statement of the biology problem random-edge-auso-semismooth-fitness-landscape: expected length of the random-edge adaptive walk on semismooth fitness landscapes, modelled by acyclic unique sink orientations (AUSOs) of cubes.

Reviewer decisions recorded here. The upper branch uses the brief-literal constant: there exists a real c with 1 < c and c < 9/5 such that every AUSO and every starting vertex has expected random-edge length at most c to the power n. The value 9/5 is the literal bound from the brief, not the sharper constant from the literature. The lower branch uses an eventually-for-all formulation: there exist c and alpha with 0 < c and 1/2 < alpha such that eventually in n there is an AUSO and a starting vertex whose expected length is at least 2 to the power (c times n to the power alpha). Eventuality is the forall-eventually reading of the asymptotic lower bound.

The expected length is defined by a finite recursion unfolding the random-edge rule: zero fuel gives zero, and each step adds one plus the average of the successor values over the outgoing neighbours, with fuel 2 to the power n, which exceeds every possible walk length since the ranking grows strictly along outgoing edges and takes values below 2 to the power n.
-/

namespace Bio

namespace RandomEdgeAUSO

abbrev Cube (n : ℕ) := Fin n → Bool

def flipAt {n : ℕ} (v : Cube n) (i : Fin n) : Cube n :=
  Function.update v i (!(v i))

def IsSinkIn {n : ℕ} (orient : Cube n → Fin n → Bool) (p : Fin n → Option Bool) (v : Cube n) : Prop :=
  (∀ i b, p i = some b → v i = b) ∧ (∀ i, p i = none → orient v i = false)

structure AUSO (n : ℕ) where
  orient : Cube n → Fin n → Bool
  consistent : ∀ v i, orient (flipAt v i) i = !(orient v i)
  rank : Cube n → ℕ
  rank_lt : ∀ v, rank v < 2 ^ n
  rank_mono : ∀ v i, orient v i = true → rank v < rank (flipAt v i)
  face_unique_sink : ∀ p : Fin n → Option Bool, ∃! v, IsSinkIn orient p v

def outIdx {n : ℕ} (O : AUSO n) (v : Cube n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => O.orient v i = true)

noncomputable def expAux {n : ℕ} (O : AUSO n) : ℕ → Cube n → ℝ
  | 0, _ => 0
  | k + 1, v =>
      if (outIdx O v).card = 0 then 0
      else 1 + (∑ i ∈ outIdx O v, expAux O k (flipAt v i)) / ((outIdx O v).card : ℝ)

noncomputable def expSteps {n : ℕ} (O : AUSO n) (v : Cube n) : ℝ :=
  expAux O (2 ^ n) v

end RandomEdgeAUSO

theorem random_edge_auso_semismooth_fitness_landscape.statement :
    (∃ c α : ℝ, 0 < c ∧ 1 / 2 < α ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∃ O : RandomEdgeAUSO.AUSO n, ∃ v : RandomEdgeAUSO.Cube n,
        (2 : ℝ) ^ (c * (n : ℝ) ^ α) ≤ RandomEdgeAUSO.expSteps O v) ∨
    (∃ c : ℝ, 1 < c ∧ c < 9 / 5 ∧ ∀ n : ℕ, ∀ O : RandomEdgeAUSO.AUSO n,
      ∀ v : RandomEdgeAUSO.Cube n, RandomEdgeAUSO.expSteps O v ≤ c ^ n) := by
  sorry

end Bio
