import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Defs
import Mathlib.Logic.Function.Iterate

open scoped BigOperators

universe u v w

/-- Orient each tree edge toward the root. The root is fixed by the parent map. -/
structure GrinbergLiber.RootedTree (V : Type u) where
  root : V
  parent : V → V
  parent_root : parent root = root
  reaches_root : ∀ x, ∃ n : ℕ, parent^[n] x = root

/-- The non-root endpoint uniquely specifies an edge. -/
abbrev GrinbergLiber.Edge {V : Type u} (tree : GrinbergLiber.RootedTree V) :=
  {x : V // x ≠ tree.root}

def GrinbergLiber.IsLeaf {V : Type u} (tree : GrinbergLiber.RootedTree V) (x : V) :
    Prop :=
  ∀ y, y ≠ tree.root → tree.parent y ≠ x

/-- Count selected leaves whose path to the root crosses the specified edge. -/
noncomputable def GrinbergLiber.descendantCount {V : Type u} {X : Type v}
    (tree : GrinbergLiber.RootedTree V) (leaf : X ↪ V)
    (e : GrinbergLiber.Edge tree) (selected : Finset X) : ℕ := by
  classical
  exact (selected.filter fun x => ∃ n : ℕ, tree.parent^[n] (leaf x) = e.val).card

noncomputable def GrinbergLiber.score {V : Type u} {X : Type v} {Γ : Type w}
    [Fintype V] [AddCommGroup Γ] (tree : GrinbergLiber.RootedTree V) (leaf : X ↪ V)
    (φ : GrinbergLiber.Edge tree → ℕ → Γ) (selected : Finset X) : Γ := by
  classical
  exact ∑ e : GrinbergLiber.Edge tree, φ e (GrinbergLiber.descendantCount tree leaf e selected)

/-- A family of paths with the prescribed starts and ordered terminal prefix.
The flattened vertex list is nodup, so each path is simple and paths are mutually disjoint. -/
def GrinbergLiber.HasLinkage {X : Type v} (arc : X → X → Prop)
    (terminals : List X) (selected : Finset X) : Prop :=
  selected.card ≤ terminals.length ∧
    ∃ paths : List (List X),
      paths.flatten.Nodup ∧
      (∀ x, (∃ path ∈ paths, path.head? = some x) ↔ x ∈ selected) ∧
      List.Forall₂ (fun path terminal => path.IsChain arc ∧ path.getLast? = some terminal)
        paths (terminals.take selected.card)

/-- Grinberg and Liber, Question 6.1, with the digraph on the leaf ground set itself. -/
def wishpool_target_prop : Prop := by
  classical
  exact
    ∀ (V : Type u) [Fintype V] (X : Type v) [Fintype X]
      (Γ : Type w) [AddCommGroup Γ] [LinearOrder Γ],
      (∀ a b c : Γ, a ≤ b → a + c ≤ b + c) →
      ∀ (tree : GrinbergLiber.RootedTree V) (leaf : X ↪ V),
        (∀ x, GrinbergLiber.IsLeaf tree (leaf x)) →
        ∀ (φ : GrinbergLiber.Edge tree → ℕ → Γ),
          (∀ (e : GrinbergLiber.Edge tree) (j : ℕ),
            1 ≤ j → j < GrinbergLiber.descendantCount tree leaf e Finset.univ →
              φ e (j - 1) - φ e j ≤ φ e j - φ e (j + 1)) →
          ∃ (arc : X → X → Prop) (terminals : List X), terminals.Nodup ∧
            ∀ selected : Finset X,
              (∀ other : Finset X, other.card = selected.card →
                GrinbergLiber.score tree leaf φ other ≤ GrinbergLiber.score tree leaf φ selected) ↔
              GrinbergLiber.HasLinkage arc terminals selected
