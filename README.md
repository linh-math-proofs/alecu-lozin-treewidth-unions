# A Lower Bound $k \ge 3$ on Tree–Caterpillar Gluing Treewidth

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24618559.svg)](https://doi.org/10.5281/zenodo.24618559)


**Author:** Linh V. H. Le  
**Informal Exposition (AI-Generated):** [`NOTE.md`](NOTE.md)  
**Lean 4 Problem Statement (<60 lines):** [`AlecuLozin/Statement.lean`](AlecuLozin/Statement.lean)  
**Lean 4 Proof:** [`AlecuLozin/Proof.lean`](AlecuLozin/Proof.lean) (`leanprover/lean4:v4.33.1`, Mathlib `v4.33.1`)  
**Exact $h = 13$ Threshold Script:** [`scripts/verify_h13_threshold.py`](scripts/verify_h13_threshold.py)

## Overview

> **Author & AI Disclosure:** The author has no mathematics background. Both the mathematical proof search and the informal exposition (`NOTE.md`) were generated entirely by AI agents and mechanically verified against the concise formal problem specification in Lean 4 (`Statement.lean`).

This repository contains a mathematical note (`NOTE.md`), an exact threshold script, and a machine-checked Lean 4 formalization studying Section 5, Question 1 of B. Alecu, V. Lozin, D. A. Quiroz, R. Rabinovich, I. Razgon, and V. Zamaraev, *"The treewidth and pathwidth of graph unions"*, *SIAM Journal on Discrete Mathematics* **38**(1) (2024), 261–276 (`doi:10.1137/22M1524047`, preprint `arXiv:2202.07752v2`):

* **Preprint Question 1 (`arXiv:2202.07752v2`):** *"Is it always possible to glue a tree and a caterpillar to a graph of treewidth at most 2?"* — **Answer: No** (`AlecuLozin.alecu_lozin_question_1_false`, verified in Lean 4).
* **Published *SIDMA* (2024) Question 1:** *"What is the least $k \le 5$ such that it is always possible to glue a tree and a caterpillar to a graph of treewidth at most $k$?"* — **Establishes $k \ge 3$** (narrowing the open range to $3 \le k \le 5$).

Notably, small-graph experiments find no counterexamples because every double star glues with the perfect binary tree $T_2(2^h - 1)$ to treewidth $\le 2$ for all $2 \le h \le 12$ ($n \le 4{,}095$); the first obstruction appears at **$h = 13$ ($n = 8{,}191$)** for $C(2{,}709, 5{,}480)$ via a signed-subtree sparsity bound, and covers $1 - o(1)$ of double stars as $h \to \infty$.

## Reproducing the Verification

Requires [`elan`](https://github.com/leanprover/elan) (`leanprover/lean4:v4.33.1`):

```bash
lake exe cache get
lake build
lake env leanchecker AlecuLozin
python3 scripts/verify_h13_threshold.py
```

## Methodology

Developed using an AI-assisted mathematical search and verification workflow (Claude and Gemini) directed and verified by the author.

## License

Apache License 2.0 (see [`LICENSE`](LICENSE)).
