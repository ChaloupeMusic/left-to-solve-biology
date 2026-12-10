import Mathlib

/-!
Formal statement of the biology problem group-testing-hu-hwang-wang-cutoff:
Hu-Hwang-Wang cutoff conjecture in adaptive group testing: is individual
testing optimal whenever n ≤ 3d?
https://lefttosolve.com/biology/p/group-testing-hu-hwang-wang-cutoff

Encoding used below, for reviewer scrutiny. The items are the elements
of Fin n. A hidden defective set is a Finset (Fin n) of cardinality d.
A test is a Finset (Fin n); its outcome is positive when the test and
the defective set have a common element, and negative otherwise. The
follow function walks a decision tree under these outcomes: at a node
it goes to the positive subtree when the intersection of the test and
the defective set is nonempty, written here as test ∩ defective ≠ ∅,
and to the negative subtree when the intersection is empty. A leaf
carries the claimed defective set. ValidFor d tree says that walking
the tree under every defective set of cardinality d ends at the leaf
claiming that very set, so the tree identifies the defectives exactly.
The depth of a tree is the worst case number of tests on a root to
leaf path: 0 at a leaf and 1 + max (depth neg) (depth pos) at a node.

ExactMinimax d n says that the minimax worst case number of tests
equals n - 1, without introducing a separate minimax function. The
first conjunct says every valid tree has depth at least n - 1, so no
adaptive strategy uses fewer than n - 1 tests in the worst case. The
second conjunct says some valid tree has depth at most n - 1, so
n - 1 tests always suffice. In the theorem the subtraction n - 1 is
truncated natural subtraction, which is the ordinary predecessor for
every n in the five pairs, since each such n is at least 6.

The theorem asserts ExactMinimax for the five certified progress
pairs (d, n) = (2, 6), (3, 8), (3, 9), (4, 11), (4, 12), namely the
small cases with 21/8 < n/d ≤ 3 listed in the problem. No test is
excluded: empty tests, repeated tests and tests of already resolved
items are allowed as nodes, and leaves may claim any Finset; such
choices only waste tests, and the lower bound conjunct must rule out
every valid tree, wasteful ones included. Leaves never reached under
a defective set of cardinality d are unconstrained, as they should
be. The theorem body is left open; it is the obligation a later proof
file must discharge.
-/

namespace Bio.group_testing_hu_hwang_wang_cutoff

/-- Adaptive decision tree for items indexed by Fin n: a leaf claims a
defective set, a node tests a set and continues in the negative or
positive subtree according to the outcome. -/
inductive DecisionTree (n : ℕ) where
  | leaf (claimed : Finset (Fin n)) : DecisionTree n
  | node (test : Finset (Fin n)) (neg : DecisionTree n)
      (pos : DecisionTree n) : DecisionTree n

/-- Worst case number of tests on a root to leaf path. -/
def depth {n : ℕ} : DecisionTree n → ℕ
  | .leaf _ => 0
  | .node _ neg pos => 1 + max (depth neg) (depth pos)

/-- The leaf claim reached when the hidden defective set is the
second argument: a test is positive exactly when it meets the
defective set. -/
def follow {n : ℕ} : DecisionTree n → Finset (Fin n) → Finset (Fin n)
  | .leaf claimed, _ => claimed
  | .node test neg pos, defective =>
      if (test ∩ defective) = ∅ then follow neg defective
      else follow pos defective

/-- The tree identifies exactly d defectives: every defective set of
cardinality d reaches the leaf claiming itself. -/
def ValidFor (d : ℕ) {n : ℕ} (tree : DecisionTree n) : Prop :=
  ∀ defective : Finset (Fin n), defective.card = d →
    follow tree defective = defective

/-- The exact minimax worst case number of tests for n items with
exactly d defectives equals n - 1: every valid tree needs depth at
least n - 1, and some valid tree has depth at most n - 1. -/
def ExactMinimax (d n : ℕ) : Prop :=
  (∀ tree : DecisionTree n, ValidFor d tree → n - 1 ≤ depth tree) ∧
    (∃ tree : DecisionTree n, ValidFor d tree ∧ depth tree ≤ n - 1)

end Bio.group_testing_hu_hwang_wang_cutoff

theorem Bio.group_testing_hu_hwang_wang_cutoff.statement :
    Bio.group_testing_hu_hwang_wang_cutoff.ExactMinimax 2 6 ∧
      Bio.group_testing_hu_hwang_wang_cutoff.ExactMinimax 3 8 ∧
      Bio.group_testing_hu_hwang_wang_cutoff.ExactMinimax 3 9 ∧
      Bio.group_testing_hu_hwang_wang_cutoff.ExactMinimax 4 11 ∧
      Bio.group_testing_hu_hwang_wang_cutoff.ExactMinimax 4 12 := by
  sorry
