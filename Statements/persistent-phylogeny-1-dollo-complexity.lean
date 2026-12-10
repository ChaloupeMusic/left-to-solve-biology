import Mathlib

/-!
# Complexity of the 1-Dollo (persistent) perfect phylogeny problem: in P, or NP-complete?

DRAFT for human review (agent J, 10 Dec 2026). The problem is a dichotomy question. A disjunction `InP ∨ NPComplete`
is NOT a tautology here (if P ≠ NP a problem in NP may be neither), so the statement is the disjunction, with both
complexity classes expressed through Mathlib's `Turing.TM2ComputableInPolyTime` (multi-stack Turing machines,
polynomial step bound in the input length).

Instances: `B : List (List Bool)` (rows = cells/clones, columns = mutations); ragged inputs are "no" instances.
`Dollo1 B`: there is a rooted tree, with nodes labelled by vectors in `{0,1}^n` (root all-zero), in which every
character is gained (0 → 1 along an edge) exactly once and lost (1 → 0) at most once, and every row of `B` labels
some node. (Rows at internal nodes, and extra unlabelled nodes, do not change the yes/no answer: a pendant leaf with
the same label can be added; this is the usual decision version.) Trees: nodes `Fin m`, root `0`, `parent i < i`.

Encodings (alphabet `Option (Option Bool)`): a matrix is its rows, each row its bits `some (some b)` followed by a
separator `none`. NP: a polytime verifier taking a certificate in `List Bool` (encoded with `some (some b)`, then the
marker `some none`) and the instance, with certificates of polynomial length. NP-hardness: a polytime many-one
reduction from 3-SAT; formulas are lists of clauses of at most 3 literals `(variable, polarity)`, a literal encoded as
`some (some polarity)` followed by the variable index in unary (`some none` repeated), a clause ended by `none`.
(Unary variable indices keep 3-SAT NP-hard, since variables can be renamed to indices below the formula size.)
-/

namespace Bio.persistent_phylogeny_1_dollo_complexity

/-- The 1-Dollo phylogeny property. -/
def Dollo1 (B : List (List Bool)) : Prop :=
  ∃ n : ℕ, (∀ r ∈ B, r.length = n) ∧
    ∃ (m : ℕ) (parent : Fin (m + 1) → Fin (m + 1)) (label : Fin (m + 1) → Fin n → Bool),
      (∀ i : Fin (m + 1), i ≠ 0 → parent i < i) ∧
      (∀ c, label 0 c = false) ∧
      (∀ c : Fin n,
        (Finset.univ.filter (fun i : Fin (m + 1) =>
          i ≠ 0 ∧ label (parent i) c = false ∧ label i c = true)).card = 1 ∧
        (Finset.univ.filter (fun i : Fin (m + 1) =>
          i ≠ 0 ∧ label (parent i) c = true ∧ label i c = false)).card ≤ 1) ∧
      ∀ r ∈ B, ∃ i : Fin (m + 1), ∀ c : Fin n, label i c = r.getD c false

/-- Encoding of an instance. -/
def encMat (B : List (List Bool)) : List (Option (Option Bool)) :=
  B.flatMap (fun r => r.map (fun b => some (some b)) ++ [none])

/-- Encoding of a (certificate, instance) pair. -/
def encPair (p : List Bool × List (List Bool)) : List (Option (Option Bool)) :=
  p.1.map (fun b => some (some b)) ++ [some none] ++ encMat p.2

/-- 3-CNF formulas: clauses of at most three literals `(variable, polarity)`. -/
def Is3CNF (φ : List (List (ℕ × Bool))) : Prop := ∀ C ∈ φ, C.length ≤ 3

def Satisfiable (φ : List (List (ℕ × Bool))) : Prop :=
  ∃ a : ℕ → Bool, ∀ C ∈ φ, ∃ l ∈ C, a l.1 = l.2

def encCNF (φ : List (List (ℕ × Bool))) : List (Option (Option Bool)) :=
  φ.flatMap (fun C => C.flatMap (fun l => some (some l.2) :: List.replicate l.1 (some none)) ++ [none])

/-- 1-Dollo is decidable in polynomial time. -/
def InP : Prop :=
  ∃ f : List (List Bool) → Bool,
    Nonempty (Turing.TM2ComputableInPolyTime encMat Computability.encodeBool f) ∧
    ∀ B, f B = true ↔ Dollo1 B

/-- 1-Dollo is in NP (polytime verifier, polynomial-length certificates). -/
def InNP : Prop :=
  ∃ (V : List Bool × List (List Bool) → Bool) (q : Polynomial ℕ),
    Nonempty (Turing.TM2ComputableInPolyTime encPair Computability.encodeBool V) ∧
    ∀ B, Dollo1 B ↔ ∃ w : List Bool, w.length ≤ q.eval (encMat B).length ∧ V (w, B) = true

/-- 3-SAT reduces to 1-Dollo by a polytime many-one reduction. -/
def NPHard : Prop :=
  ∃ red : List (List (ℕ × Bool)) → List (List Bool),
    Nonempty (Turing.TM2ComputableInPolyTime encCNF encMat red) ∧
    ∀ φ, Is3CNF φ → (Satisfiable φ ↔ Dollo1 (red φ))

theorem statement : InP ∨ (InNP ∧ NPHard) := by
  sorry

end Bio.persistent_phylogeny_1_dollo_complexity
