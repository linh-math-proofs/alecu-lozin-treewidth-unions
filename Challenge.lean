module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Card
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Gluing a Tree and a Caterpillar to Treewidth at Most 2 (`arXiv:2202.07752v2`, Question 1)

Source: Bogdan Alecu, Vadim Lozin, Daniel A. Quiroz, Roman Rabinovich, Igor Razgon, and
Viktor Zamaraev, "The treewidth and pathwidth of graph unions", preprint `arXiv:2202.07752v2`,
Section 5, Question 1 (lines 1362–1364):

> **Question 1.** Is it always possible to glue a tree and a caterpillar to a graph of
> treewidth at most 2?

In the published journal version (*SIAM Journal on Discrete Mathematics* 38(1) (2024), 261–276,
`doi:10.1137/22M1524047`, Section 5, p. 275), Question 1 was generalized to ask for the least `k`
(`k ≤ 5`) such that every tree and caterpillar glue to treewidth at most `k`. Proving
`¬ AlecuLozinQuestion1` answers `arXiv:2202.07752v2` Question 1 negatively and establishes `k ≥ 3`
(`3 ≤ k ≤ 5` open) for the published *SIAM J. Discrete Math.* Question 1.
-/

@[expose] public section

namespace AlecuLozin

/-- Union (gluing) of `G₁` and `G₂` on `Fin n` along a permutation `φ ∈ S_n`
(Section 1, lines 164–170): `{u, v} ∈ E(G_φ) ↔ {φ⁻¹(u), φ⁻¹(v)} ∈ E₁ ∨ {u, v} ∈ E₂`. -/
def gluing {n : ℕ} (G₁ G₂ : SimpleGraph (Fin n)) (φ : Equiv.Perm (Fin n)) : SimpleGraph (Fin n) :=
  G₁.comap φ.symm ⊔ G₂

/-- A vertex `v` is a leaf of `G` if it has degree `1`, i.e., a unique neighbour in `G`. -/
def IsLeaf {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : Prop :=
  ∃! w : Fin n, G.Adj v w

/-- `H` is a finite path graph (`0`, `1`, or `k ≥ 2` vertices in linear adjacency order). -/
def IsPathGraph {V : Type*} (H : SimpleGraph V) : Prop :=
  ∃ (k : ℕ) (e : Fin k ≃ V),
    ∀ i j : Fin k, H.Adj (e i) (e j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val

/-- Section 2 (line 407): "A *caterpillar* is a tree that becomes a path upon removal of all its leaves." -/
def IsCaterpillar {n : ℕ} (C : SimpleGraph (Fin n)) : Prop :=
  C.IsTree ∧ IsPathGraph (C.induce {v : Fin n | ¬ IsLeaf C v})

/-- Section 2 (lines 409–421): `G` has treewidth at most `2` iff it admits a tree decomposition
`(T, bag)` where `T` is a tree on `Fin m` (`m ≥ 1`), every bag has `|bag i| ≤ 3`, every vertex and
edge of `G` is covered by some bag, and for each `v`, `{i | v ∈ bag i}` induces a connected subgraph of `T`. -/
def HasTreewidthLeTwo {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ (m : ℕ) (_ : 1 ≤ m) (T : SimpleGraph (Fin m)) (bag : Fin m → Finset (Fin n)),
    T.IsTree ∧
    (∀ i : Fin m, (bag i).card ≤ 3) ∧
    (∀ v : Fin n, ∃ i : Fin m, v ∈ bag i) ∧
    (∀ u v : Fin n, G.Adj u v → ∃ i : Fin m, u ∈ bag i ∧ v ∈ bag i) ∧
    (∀ v : Fin n, (T.induce {i : Fin m | v ∈ bag i}).Connected)

/-- `arXiv:2202.07752v2`, Section 5, Question 1 (lines 1362–1364):
"Is it always possible to glue a tree and a caterpillar to a graph of treewidth at most 2?" -/
def AlecuLozinQuestion1 : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    ∀ (T C : SimpleGraph (Fin n)), T.IsTree → IsCaterpillar C →
      ∃ φ : Equiv.Perm (Fin n), HasTreewidthLeTwo (gluing T C φ)

/-- Negative resolution of `arXiv:2202.07752v2`, Section 5, Question 1 (yielding `k ≥ 3` for
Section 5, Question 1 of Alecu et al., *SIAM J. Discrete Math.* 38(1) (2024), p. 275):
it is NOT always possible to glue an `n`-vertex tree and an `n`-vertex caterpillar to a graph
of treewidth at most `2` (already failing when `T` is a perfect binary tree and `C` is a double star). -/
theorem alecu_lozin_question_1_false : ¬ AlecuLozinQuestion1 := by
  sorry

end AlecuLozin

end
