# A Lower Bound k >= 3 on Tree-Caterpillar Gluing Treewidth

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Zenodo Archive (Concept DOI):** [https://doi.org/10.5281/zenodo.24618805](https://doi.org/10.5281/zenodo.24618805)  
**Source Problem:** [arXiv:2202.07752](https://arxiv.org/abs/2202.07752)  
**Read:** [Research Note](NOTE.pdf) · [Review Guide](REVIEW_GUIDE.md)

In the preprint version (arXiv:2202.07752v2, Section 5, Question 1) of The treewidth and pathwidth of graph unions, Alecu, Lozin, Quiroz, Rabinovich, Razgon, and Zamaraev asked whether every tree and caterpillar on n vertices can be glued to a graph of treewidth at most 2, and in the published journal version (SIAM J. Discrete Math. 38(1), 2024, 261-276, Section 5, Question 1) generalized the question to ask for the least k <= 5 such that every tree and caterpillar glue to a graph of treewidth at most k. We show that while every double star glues with the perfect binary tree T_2(2^h - 1) to treewidth at most 2 for all h <= 12 (n <= 4,095), a signed-subtree sparsity obstruction appears at h = 13 (n = 8,191, smallest unglueable double star C(2,709, 5,480)), and asymptotically 1 - o(1) of double stars fail as h -> infinity. This answers Question 1 of arXiv:2202.07752v2 in the negative and establishes k >= 3 (3 <= k <= 5 open) for Question 1 of SIAM J. Discrete Math. (2024).

- **Axioms.** Every verified theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` holds `sorry` stubs by design as the challenge specification.
- **Versions.** Lean `v4.35.0` (`leanprover/lean4:v4.35.0`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- **Size.** 5 Lean modules (1,546 lines total), including the 73-line standalone specification [`Challenge.lean`](Challenge.lean).

## What is proved

The formal statement is fixed in [`Challenge.lean`](Challenge.lean) (73 lines, SHA-256 `8e73a8aeafb82917…`), which imports only Mathlib and contains the definitions, sanity anchors, and target theorem statement(s). What a human reviewer must check is only `Challenge.lean` and the Mathlib definitions it uses; Lean's kernel checks everything else.

| declaration | role | module |
|---|---|---|
| `AlecuLozin.alecu_lozin_question_1_false` | main verified theorem | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |

**Dictionary to the paper:**

| Lean | Paper |
|---|---|
| `AlecuLozin.gluing` | Graph gluing G_φ = ([n], φ(E(G_1)) ∪ E(G_2)) along a permutation φ in S_n |
| `AlecuLozin.IsLeaf` | Degree-1 vertex (unique neighbor) in a simple graph on Fin n |
| `AlecuLozin.IsPathGraph` | Finite path graph P_k (k >= 0 vertices in linear adjacency order) |
| `AlecuLozin.IsCaterpillar` | Caterpillar: a tree whose non-leaf vertices induce a path |
| `AlecuLozin.HasTreewidthLeTwo` | Treewidth at most 2 via existence of a tree decomposition (T, bag) with |bag i| <= 3 |
| `AlecuLozin.AlecuLozinQuestion1` | arXiv:2202.07752v2 Section 5, Question 1: every n-vertex tree and caterpillar glue to treewidth <= 2 |
| `AlecuLozin.alecu_lozin_question_1_false` | Theorem 1: ¬ AlecuLozinQuestion1 (at h = 400, n = 2^400 - 1) |

**Scope:** Proves ¬ AlecuLozin.AlecuLozinQuestion1 (Theorem 1 at h = 400, n = 2^400 - 1): there exist an n-vertex tree T (the perfect binary tree T_2(2^h - 1)) and an n-vertex caterpillar C (a double star C(a, n - 2 - a)) such that for every permutation φ in S_n, the gluing T ∪_φ C does not admit a tree decomposition of width at most 2. Verified using only standard Lean axioms (propext, Quot.sound, Classical.choice).

**Mechanization boundary:** Theorem 1 (¬ AlecuLozinQuestion1 via the signed-subtree sparsity obstruction on the perfect binary tree T_2(2^400 - 1) and double stars) is completely mechanized in Lean 4 using only standard axioms (Challenge.lean, AlecuLozin/Statement.lean, AlecuLozin/Proof.lean, Solution.lean). Proposition 2 (exact Aut(T_2)-orbit threshold showing h <= 12 always glues and h = 13, n = 8,191 first fails at a = 2,709) is proved in NOTE.md and independently verified by scripts/verify_h13_threshold.py.

See [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) for the verbatim specification, module map, and full trust-base audit.

## Verification status

| check | result |
|---|---|
| Lean kernel & Comparator | PASS — verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` (`0` `sorry` in proof modules; axioms: `propext`, `Classical.choice`, `Quot.sound`). |
| Static anti-cheating scan | PASS (`files=5 violations=0`) — comment-stripped scan for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, and metaprogramming (`Challenge.lean` target stubs exempt from `sorry` only). |
| Frozen specification digests | `Challenge.lean` `8e73a8aeafb82917…` (full SHA-256 in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)). |
| GitHub Actions preflight | [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar Mechanical Preflight on `main`. |
| Companion computational sanity check | PASS — [`scripts/verify_h13_threshold.py`](scripts/verify_h13_threshold.py) (finite/numerical checks accompanying the paper proof, not a formal proof; Python 3 standard library only). |

## How to verify

**Prerequisites:**
- **Lean / elan:** Install [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.35.0` from `lean-toolchain`). Allow ~7 GB of disk space for the prebuilt Mathlib `.olean` cache.
- **Comparator (optional full replay):** On Linux, `lake comparator --paranoid` uses `bubblewrap` (`bwrap`, e.g. `sudo apt install bubblewrap`).
- **Python 3.10+:** Standard library only (no third-party packages required).

```bash
git clone https://github.com/linh-math-proofs/alecu-lozin-treewidth-unions
cd alecu-lozin-treewidth-unions
lake exe cache get   # fetch prebuilt Mathlib .olean files
lake build
lake env lean --stdin <<< $'import Solution\n#print axioms AlecuLozin.alecu_lozin_question_1_false'
lake comparator --paranoid   # independent kernel & spec-equivalence check (Linux + bwrap)
python3 scripts/verify_h13_threshold.py
```

## Repository layout

| path | what |
|---|---|
| [`NOTE.pdf`](NOTE.pdf) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`Challenge.lean`](Challenge.lean) | **Trusted specification** (standalone problem definitions, sanity anchors, and target theorem) |
| [`Solution.lean`](Solution.lean) | Top-level Lean 4 proof assembly |
| [`AlecuLozin/Proof.lean`](AlecuLozin/Proof.lean), [`AlecuLozin/Statement.lean`](AlecuLozin/Statement.lean), [`AlecuLozin.lean`](AlecuLozin.lean) | Supporting Lean 4 proof modules |
| [`comparator.json`](comparator.json) | Comparator target declarations and permitted axiom list |
| [`formalization.yaml`](formalization.yaml) | Machine-readable formalization metadata (Palomar / Mathlib initiative schema v0.4) |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned Lean toolchain and Mathlib dependency versions |
| [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) | Human review guide: verbatim specification, module map, anti-cheating scan, and trust base |
| [`scripts/verify_h13_threshold.py`](scripts/verify_h13_threshold.py) | Independent standalone verification script(s) |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) | Citation metadata and Apache-2.0 license |

## Trust base

You trust:
- the Lean `v4.35.0` kernel;
- Mathlib (`56a005855ea1`) and its pinned dependencies in `lake-manifest.json`;
- [`Challenge.lean`](Challenge.lean) (or the top-level theorem statements) and the Mathlib definitions it uses.

All proof modules are compiled from source and checked by Lean's kernel.

## Notes

- **AI assistance.** The proof search, computational verification, Lean formalization, and exposition were developed with extensive assistance from AI language models. AI systems are not authors; the author takes full responsibility for the released work.

## License

This repository is licensed under the Apache License, Version 2.0 (SPDX: `Apache-2.0`); see [`LICENSE`](LICENSE).

## Citation

Citation metadata is also provided in [`CITATION.cff`](CITATION.cff):

```bibtex
@misc{le_2026_alecu_lozin_treewidth_unions,
  author       = {Linh V. H. Le},
  title        = {A Lower Bound k >= 3 on Tree-Caterpillar Gluing Treewidth},
  year         = {2026},
  doi          = {10.5281/zenodo.24618805},
  url          = {https://doi.org/10.5281/zenodo.24618805}
}
```
