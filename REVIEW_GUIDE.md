# Review guide: A Lower Bound k >= 3 on Tree-Caterpillar Gluing Treewidth

This guide is for human readers auditing the formalization on GitHub without installing Lean. The accompanying mathematical exposition is in [`NOTE.pdf`](NOTE.pdf).

- **Permanent archive (Zenodo Concept DOI):** [https://doi.org/10.5281/zenodo.24618805](https://doi.org/10.5281/zenodo.24618805)
- **Source problem:** [arXiv:2202.07752](https://arxiv.org/abs/2202.07752)
- **Pinned toolchain:** `leanprover/lean4:v4.35.0`, Mathlib `56a005855ea1`

## 1. The trusted specification

A single standalone specification file, [`Challenge.lean`](Challenge.lean), fixes what is proved. It imports only Mathlib submodules and contains the definitions, sanity anchors, and target theorem statement(s). **This is the only Lean file whose mathematical meaning a human reviewer needs to check; Lean's kernel and Comparator check everything else.**

| file | lines | SHA-256 |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 73 | `8e73a8aeafb829177eff2a01def5f71aadc1f0738fd79fbc4a899ebda82d8e26` |
| [`comparator.json`](comparator.json) | 13 | `df9a98a604b77a675d976d1553c57c27f90b7c52b601f35ada6f3937da120c90` |

**Comparator verification contract (`comparator.json`):**

- **Target theorem(s):** `AlecuLozin.alecu_lozin_question_1_false`
- **Permitted axioms:** `propext, Classical.choice, Quot.sound`

### Verbatim `Challenge.lean`

```lean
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
```

## 2. Dictionary to the paper and mechanization boundary

| Lean | Paper |
|---|---|
| `AlecuLozin.gluing` | Graph gluing G_φ = ([n], φ(E(G_1)) ∪ E(G_2)) along a permutation φ in S_n |
| `AlecuLozin.IsLeaf` | Degree-1 vertex (unique neighbor) in a simple graph on Fin n |
| `AlecuLozin.IsPathGraph` | Finite path graph P_k (k >= 0 vertices in linear adjacency order) |
| `AlecuLozin.IsCaterpillar` | Caterpillar: a tree whose non-leaf vertices induce a path |
| `AlecuLozin.HasTreewidthLeTwo` | Treewidth at most 2 via existence of a tree decomposition (T, bag) with |bag i| <= 3 |
| `AlecuLozin.AlecuLozinQuestion1` | arXiv:2202.07752v2 Section 5, Question 1: every n-vertex tree and caterpillar glue to treewidth <= 2 |
| `AlecuLozin.alecu_lozin_question_1_false` | Theorem 1: ¬ AlecuLozinQuestion1 (at h = 400, n = 2^400 - 1) |

- **Formalized scope:** Proves ¬ AlecuLozin.AlecuLozinQuestion1 (Theorem 1 at h = 400, n = 2^400 - 1): there exist an n-vertex tree T (the perfect binary tree T_2(2^h - 1)) and an n-vertex caterpillar C (a double star C(a, n - 2 - a)) such that for every permutation φ in S_n, the gluing T ∪_φ C does not admit a tree decomposition of width at most 2. Verified using only standard Lean axioms (propext, Quot.sound, Classical.choice).
- **Mechanization boundary:** Theorem 1 (¬ AlecuLozinQuestion1 via the signed-subtree sparsity obstruction on the perfect binary tree T_2(2^400 - 1) and double stars) is completely mechanized in Lean 4 using only standard axioms (Challenge.lean, AlecuLozin/Statement.lean, AlecuLozin/Proof.lean, Solution.lean). Proposition 2 (exact Aut(T_2)-orbit threshold showing h <= 12 always glues and h = 13, n = 8,191 first fails at a = 2,709) is proved in NOTE.md and independently verified by scripts/verify_h13_threshold.py.
- **Statement divergences from source paper:** None; Challenge.lean formalizes verbatim Section 5, Question 1 of arXiv:2202.07752v2 (and hence establishes k >= 3 for Section 5, Question 1 of SIAM J. Discrete Math. 38(1), 2024). The sharp finite threshold at h = 13 (n = 8,191, Proposition 2) is established in NOTE.md and scripts/verify_h13_threshold.py.

## 3. Proof architecture and module map

Challenge.lean fixes the standalone definitions (gluing, IsLeaf, IsPathGraph, IsCaterpillar, HasTreewidthLeTwo, AlecuLozinQuestion1) and target theorem stub AlecuLozin.alecu_lozin_question_1_false. AlecuLozin/Statement.lean mirrors the definitions; AlecuLozin/Proof.lean proves (1) treewidth <= 2 forbids K_4 minors via leaf-elimination induction on tree decompositions, (2) any tw <= 2 gluing of T_2(2^h - 1) with a double star has at most 36 crossing edges in the binary tree, (3) telescoping indicator functions expresses |R| as a signed sum of at most 36 subtree sizes 2^(h - l) - 1, and (4) at h = 400, 2 * 1200^36 < 2^400 - 4 yields an unachievable leaf count a by pigeonhole. Solution.lean exports the completed proof for Comparator verification.

Total Lean source: **5 modules** (**1,546 lines**).

| module | lines | key declarations / role |
|---|---:|---|
| [`AlecuLozin/Proof.lean`](AlecuLozin/Proof.lean) | 1403 | Section 1: Treewidth `≤ 2` Forbids `K_4` Minors (`no_k4_branch_sets`) |
| [`AlecuLozin/Statement.lean`](AlecuLozin/Statement.lean) | 55 | Gluing a Tree and a Caterpillar to Treewidth at Most 2 (`arXiv:2202.07752v2`, Question 1) — `gluing` (L19), `IsLeaf` (L23), `IsPathGraph` (L27), `IsCaterpillar` (L32), `HasTreewidthLeTwo` (L38), `AlecuLozinQuestion1` (L48) |
| [`AlecuLozin.lean`](AlecuLozin.lean) | 11 | `alecu_lozin_question_1_disproved` (L8) |
| [`Challenge.lean`](Challenge.lean) | 73 | Gluing a Tree and a Caterpillar to Treewidth at Most 2 (`arXiv:2202.07752v2`, Question 1) — `gluing` (L30), `IsLeaf` (L34), `IsPathGraph` (L38), `IsCaterpillar` (L43), `HasTreewidthLeTwo` (L49), `AlecuLozinQuestion1` (L59), +1 more |
| [`Solution.lean`](Solution.lean) | 4 | Supporting module |

## 4. Verification checks and anti-cheating scan

- **Static forbidden-token scan:** `files=5 violations=0` (strips Lean comments and string literals, then rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, `csimp`, `skipKernelTC`, `Lean.Elab`, `Lean.Meta`, `IO.`, and `unsafeCast`; `Challenge.lean` target stubs exempt from `sorry` only).
- **Kernel & Comparator replay:** Verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` against `comparator.json`.
- **CI mechanical preflight:** [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar's independent verification workflow on pushes to `main`.
- **Companion numerical/finite sanity check:** [`scripts/verify_h13_threshold.py`](scripts/verify_h13_threshold.py) (Python 3 standard library only) (accompanies the paper proof for finite/numerical cross-checks; not a formal proof).
- **Pinned Lake packages (`lake-manifest.json`):** `mathlib` (`56a005855e`), `plausible` (`dfa4f38190`), `LeanSearchClient` (`d6b4c7be5b`), `importGraph` (`a41f0e9a4d`), `proofwidgets` (`df72b022e5`), `aesop` (`4a174c490d`), `Qq` (`dce0ad79c4`), `batteries` (`66e469188f`), `Cli` (`c24fe6078c`)

## 5. Trust base and axioms

**Trusted:**
- The Lean `v4.35.0` kernel.
- Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and its dependencies pinned in `lake-manifest.json`.
- [`Challenge.lean`](Challenge.lean) and the Mathlib definitions it references.

**Not trusted:** All proof modules (`Solution.lean` and helper modules) are compiled from source and checked by Lean's kernel.

Every verified theorem depends only on Lean's three standard axioms: `propext` (propositional extensionality), `Classical.choice` (axiom of choice), and `Quot.sound` (soundness of quotient types). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` uses `sorry` stubs by design as the problem specification.

To inspect the axioms locally after `lake build`:

```bash
lake env lean --stdin <<< $'import Solution\n#print axioms AlecuLozin.alecu_lozin_question_1_false'
```
