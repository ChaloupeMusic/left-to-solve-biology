import Mathlib

/-!
# Hu–Hwang–Wang cutoff in adaptive group testing: M(d, n) = n - 1 for n ≤ c·d, explicit c > 21/8

DRAFT for human review (agent J, 10 Dec 2026). This is the Lean main target of the problem file ("prove
M(d,n) = n-1 for all d ≥ 1 and all n ≤ c·d with an explicit constant c > 21/8"), not the full conjecture (c = 3).

An adaptive algorithm on items `Fin n` is a binary decision tree: an internal node tests a subset `T`; the test is
positive iff `T` contains a defective, and the algorithm continues in the left subtree on a positive answer, the right
one on a negative answer. A leaf outputs its guess of the defective set. `M(d,n)` is the least `k` such that some tree
outputs the right set for every defective set of size `d` using at most `k` tests on each of them.
-/

namespace Bio.group_testing_hu_hwang_wang_cutoff

/-- Adaptive group-testing algorithms on items `Fin n`. -/
inductive Tree (n : ℕ) where
  | leaf : Finset (Fin n) → Tree n
  | node : Finset (Fin n) → Tree n → Tree n → Tree n

/-- Output of the algorithm when the defective set is `D`. -/
def Tree.output {n : ℕ} : Tree n → Finset (Fin n) → Finset (Fin n)
  | .leaf S, _ => S
  | .node T pos neg, D => if (T ∩ D).Nonempty then pos.output D else neg.output D

/-- Number of tests performed when the defective set is `D`. -/
def Tree.tests {n : ℕ} : Tree n → Finset (Fin n) → ℕ
  | .leaf _, _ => 0
  | .node T pos neg, D => 1 + if (T ∩ D).Nonempty then pos.tests D else neg.tests D

/-- The tree identifies every defective set of size exactly `d`. -/
def Tree.Correct {n : ℕ} (d : ℕ) (A : Tree n) : Prop :=
  ∀ D : Finset (Fin n), D.card = d → A.output D = D

/-- `k` tests suffice in the worst case for `d` defectives among `n` items. -/
def Solvable (d n k : ℕ) : Prop :=
  ∃ A : Tree n, A.Correct d ∧ ∀ D : Finset (Fin n), D.card = d → A.tests D ≤ k

/-- The minimax number of tests `M(d, n)`. -/
noncomputable def M (d n : ℕ) : ℕ := sInf {k | Solvable d n k}

/-- There is a rational constant `c > 21/8` such that `M(d,n) = n - 1` whenever `1 ≤ d < n ≤ c·d`. -/
theorem statement :
    ∃ c : ℚ, 21 / 8 < c ∧ ∀ d n : ℕ, 1 ≤ d → d < n → (n : ℚ) ≤ c * d → M d n = n - 1 := by
  sorry

end Bio.group_testing_hu_hwang_wang_cutoff
