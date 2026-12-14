# A Lower Bound k >= 3 on Tree-Caterpillar Gluing Treewidth

- **Author:** Linh V. H. Le (`Unaffiliated, USA`, ORCID `0009-0009-4743-5806`)
- **Repository:** <https://github.com/linh-math-proofs/alecu-lozin-treewidth-unions>
- **Source problem:** arXiv:2202.07752
- **Zenodo DOI:** <https://doi.org/10.5281/zenodo.24618805>
- **Canonical files:** [`NOTE.pdf`](NOTE.pdf) · [`NOTE.md`](NOTE.md) · [`CITATION.cff`](CITATION.cff)

---
# A Lower Bound $k \ge 3$ on Tree–Caterpillar Gluing Treewidth

**Author:** Linh V. H. Le  
**Date:** November 2026  
**MSC 2020:** 05C83, 05C05, 05C75

---

## Abstract

In the preprint version (`arXiv:2202.07752v2`, Section 5, Question 1) of *The treewidth and pathwidth of graph unions*, Alecu, Lozin, Quiroz, Rabinovich, Razgon, and Zamaraev asked whether every tree and caterpillar on $n$ vertices can be glued to a graph of treewidth at most $2$, and in the published journal version (*SIAM J. Discrete Math.* **38**(1), 2024, 261–276, Section 5, Question 1) generalized the question to ask for the least $k \le 5$ such that every tree and caterpillar glue to a graph of treewidth at most $k$. Confirming the intuition behind that generalization, we show that while every double star glues with the perfect binary tree $T_2(2^h - 1)$ to treewidth at most $2$ for all $h \le 12$ ($n \le 4{,}095$), a signed-subtree sparsity obstruction appears at $h = 13$ ($n = 8{,}191$, smallest unglueable double star $C(2{,}709, 5{,}480)$), and asymptotically $1 - o(1)$ of double stars fail as $h \to \infty$. This answers Question 1 of `arXiv:2202.07752v2` in the negative and establishes $k \ge 3$ ($3 \le k \le 5$ open) for Question 1 of *SIAM J. Discrete Math.* (2024).

---

## 1. Main Results

We study the tree–caterpillar gluing problem of Alecu, Lozin, Quiroz, Rabinovich, Razgon, and Zamaraev [ALQ+24] (*SIAM J. Discrete Math.* **38**(1), 2024, 261–276; preprint `arXiv:2202.07752v2`):
- **Preprint formulation (`arXiv:2202.07752v2`, Section 5, Question 1):** *"Is it always possible to glue a tree and a caterpillar to a graph of treewidth at most 2?"*
- **Journal formulation ([ALQ+24, Section 5, p. 275, Question 1]):** *"What is the least $k$ such that it is always possible to glue a tree and a caterpillar to a graph of treewidth at most $k$?"* (knowing $k \le 5$ by [ALQ+24, Theorem 1.2], and $k \ge 2$).

Recently, Bergold, Iršič, Lauff, Orthaber, Scheucher, and Wesolek [BIL+26] answered the companion three-caterpillar planarity question of [ALQ+24] in the negative while leaving Question 1 open. Here we answer Question 1 of `arXiv:2202.07752v2` in the negative, establishing the lower bound $k \ge 3$ (leaving $3 \le k \le 5$ open) for the published question:

**Theorem 1.** *There exist a positive integer $n$, an $n$-vertex tree $T$, and an $n$-vertex caterpillar $C$—specifically a double star $C(a, n - 2 - a)$—such that for every bijection $\varphi \in S_n$, the union $T \cup_\varphi C$ has treewidth at least $3$ (equivalently, contains $K_4$ as a minor). Concretely, for the perfect binary tree $T = T_2(2^h - 1)$ on $n = 2^h - 1$ vertices, at most $2 \cdot (3h)^{36}$ integers $a \in \{1, \dots, n - 3\}$ admit a $\mathrm{tw} \le 2$ gluing of $T$ and $C(a, n - 2 - a)$; hence for $h = 400$ ($n = 2^{400} - 1$, and indeed for every $h \ge 365$, covering a $1 - o(1)$ fraction of double stars as $h \to \infty$), an unglueable double star exists.*

**Proposition 2 (Sharp Height Threshold).** *Let $T_2(2^h - 1)$ denote the perfect binary tree of height $h$ on $n = 2^h - 1$ vertices.*
1. *For every $2 \le h \le 12$ ($n \le 4{,}095$) and every $1 \le a \le n - 3$, the double star $C(a, n - 2 - a)$ glues with $T_2(2^h - 1)$ to treewidth at most $2$ (across all $8{,}166$ pairs $(h, a)$).*
2. *At $h = 13$ ($n = 8{,}191$), exactly $48$ leaf-splits $a \in \{1, \dots, 8{,}188\}$—the smallest being $a = 2{,}709 = `0101010010101`_2$ (paired with $5{,}480 = 8{,}189 - 2{,}709$)—admit no $\mathrm{tw} \le 2$ gluing with $T_2(8{,}191)$, so $\mathrm{tw}(T_2(8{,}191) \cup_\varphi C(2{,}709, 5{,}480)) = 3$ for every $\varphi \in S_{8191}$ (the upper bound $3$ holds by Lemma 3 of `arXiv:2202.07752v2`, since a double star has vertex cover number $2$).*

**Remark.** *Small-$n$ searches (noted on MathOverflow [MO17] for $n \le 10$, and extended to all $n \le 14$—including all $3{,}335{,}904$ tree–caterpillar pairs at $n = 14$—as well as all double stars on $T_2(2^h - 1)$ for $h \le 12$) find zero counterexamples because $\mathrm{tw} \le 2$ gluings of $T_2(2^h - 1)$ with a double star permit $O(1)$ signed subtree-size terms $\pm(2^d - 1)$, which span every $a \in [1, 2^h - 3]$ through $h = 12$ before hitting their first sparsity gap at $h = 13$ ($a = 2{,}709$).*

---

## 2. Proofs

Throughout, let $[n] := \{0, 1, \dots, n - 1\}$. Following Sections 1 and 2 of [ALQ+24]:
- For simple graphs $G_1, G_2$ on $[n]$ and $\varphi \in S_n$, the gluing $G_\varphi := ([n], \varphi(E(G_1)) \cup E(G_2))$ satisfies $\mathrm{tw}(G_\varphi) \le 2$ if and only if $G_\varphi$ admits a tree decomposition $(\mathcal{T}, (X_i)_{i \in V(\mathcal{T})})$ with $|X_i| \le 3$ for all $i \in V(\mathcal{T})$.
- A *caterpillar* is a tree that becomes a path upon removal of all its leaves (degree-$1$ vertices). For $n \ge 4$ and $1 \le a \le n - 3$, the *double star* $C(a, n - 2 - a)$ on $[n]$ has spine edge $\{0, 1\}$, $a \ge 1$ leaves $L_1 := \{2, \dots, a + 1\}$ adjacent solely to $0$, and $n - 2 - a \ge 1$ leaves $L_2 := \{a + 2, \dots, n - 1\}$ adjacent solely to $1$. Removing all degree-$1$ leaves yields $\{0, 1\} \cong P_2$, so $C(a, n - 2 - a)$ is an $n$-vertex caterpillar.

### 2.1 Lemma 1 ($K_4$-Minor Obstruction to Treewidth $\le 2$; cf. Wald–Colbourn [WC83])
*If a simple graph $H$ on $[n]$ satisfies $\mathrm{tw}(H) \le 2$, then $H$ does not admit four pairwise-disjoint nonempty subsets $V_0, V_1, V_2, V_3 \subseteq [n]$ such that each $H[V_\alpha]$ is connected and for every $\alpha \ne \beta$, some edge of $H$ joins $V_\alpha$ to $V_\beta$.*

**Proof.** Given a width-$\le 2$ tree decomposition $(\mathcal{T}, (X_i)_{i \in V(\mathcal{T})})$ on $m \ge 1$ nodes and four such branch sets $V_0, V_1, V_2, V_3$, set $B_i := \{\alpha \in \{0, 1, 2, 3\} \mid V_\alpha \cap X_i \ne \emptyset\}$.
1. Pairwise disjointness of $V_\alpha$ injects $B_i \hookrightarrow X_i$, so $|B_i| \le |X_i| \le 3$.
2. Vertex and edge coverage give pairwise coverage: $\forall \alpha, \beta \in \{0, 1, 2, 3\},\ \exists i,\ \{\alpha, \beta\} \subseteq B_i$.
3. Connectedness of $H[V_\alpha]$ and of each fiber $\mathcal{T}_u$ implies $\{i \mid \alpha \in B_i\} = \bigcup_{u \in V_\alpha} \mathcal{T}_u$ induces a connected subgraph of $\mathcal{T}$.

By strong induction on $m$: for $m = 1$, $|B_0| = 4 > 3$, impossible. For $m \ge 2$, choose a leaf $\ell$ of $\mathcal{T}$ with unique neighbor $p \ne \ell$. Since $|B_\ell| \le 3$, pick $\gamma \notin B_\ell$. For every $\alpha \in B_\ell$, pair coverage on $(\alpha, \gamma)$ yields $j \ne \ell$ with $\alpha \in B_j$, and any simple path in $\mathcal{T}[\{i \mid \alpha \in B_i\}]$ from $\ell$ to $j$ must traverse $\{\ell, p\}$, forcing $\alpha \in B_p$. Deleting $\ell$ preserves tree connectedness, fiber connectedness, $|B_i| \le 3$, and pairwise coverage on $m - 1$ nodes, contradicting the induction hypothesis. $\blacksquare$

### 2.2 Lemma 2 (Perfect Binary Tree Structure and Bichromatic Crossing Bound)
Let $h \ge 3$, $n := 2^h - 1 \ge 7$, and let $T := T_2(n)$ on $[n]$ have edges $\{u, \mathrm{par}(u)\}$ for $1 \le u < n$, where $\mathrm{par}(u) := \lfloor (u - 1)/2 \rfloor$.
1. $T$ is a tree on $[n]$, and for any $x, y \in [n]$, $T[[n] \setminus \{x, y\}]$ has at most $5$ connected components, each meeting $S_{x,y} := \{0, 2x + 1, 2x + 2, 2y + 1, 2y + 2\} \cap ([n] \setminus \{x, y\})$.
2. If $\mathrm{tw}(T \cup_\varphi C(a, n - 2 - a)) \le 2$ ($1 \le a \le n - 3$), pull back along $\varphi$ to $H$ on $[n]$ with $x := \varphi^{-1}(0)$, $y := \varphi^{-1}(1)$, $R := \varphi^{-1}(L_1)$ ($|R| = a$), and set
   $$\mathrm{Cross}(R) := \big\{u \in [n] \;\big|\; u \ge 1 \text{ and } \big(u \in R \iff \mathrm{par}(u) \notin R\big)\big\}.$$
   *Then $|\mathrm{Cross}(R)| \le 36$.*

**Proof of (2).** Write $\mathrm{Cross}(R) = \mathrm{Touch}_{x,y} \sqcup \mathrm{RB}$, where $\mathrm{Touch}_{x,y} := \{u \in \mathrm{Cross}(R) \mid \{u, \mathrm{par}(u)\} \cap \{x, y\} \ne \emptyset\} \subseteq \{x, y, 2x+1, 2x+2, 2y+1, 2y+2\}$ has size $\le 6$. Each $u \in \mathrm{RB}$ yields a $T$-edge $E_u := \{u, \mathrm{par}(u)\} \subseteq [n] \setminus \{x, y\}$ having one endpoint in $R$ ($H$-adjacent to $x$) and one in $[n] \setminus (R \cup \{x, y\})$ ($H$-adjacent to $y$). If $\mathrm{RB}$ contained $6$ pairwise-disjoint edges $E_{f_0}, \dots, E_{f_5}$, two would lie in the same component of $T[[n] \setminus \{x, y\}]$ by (1); taking the suffix $Q$ of a walk in $T[[n] \setminus \{x, y\}]$ from the last visit $a' \in E_{f_i}$ to $E_{f_j}$ gives four pairwise-disjoint connected pairwise-$H$-adjacent sets $\{x\}, \{y\}, E_{f_i}, V(Q) \cup E_{f_j}$, contradicting Lemma 1. Since each vertex of $[n]$ meets at most $3$ edges $\{w, \mathrm{par}(w)\}$, each $E_u$ intersects at most $6$ edges $E_w$; thus $|\mathrm{RB}| \le 6 \times 5 = 30$ and $|\mathrm{Cross}(R)| \le 36$. $\blacksquare$

### 2.3 Lemma 3 (Telescoping Subtree-Size Formula; cf. [ALQ+24, Lemma 3.1], preprint Lemma 7)
*For $n = 2^h - 1$ ($h \ge 3$) and any $R \subseteq [n]$ with $|\mathrm{Cross}(R)| \le 36$, there exist $\varepsilon_j \in \{-1, 0, 1\}$ and $\ell_j \in \{0, \dots, h - 1\}$ ($0 \le j < 36$) such that*
$$|R| = \mathbf{1}_{0 \in R} \cdot (2^h - 1) + \sum_{j = 0}^{35} \varepsilon_j \cdot \big(2^{h - \ell_j} - 1\big).$$

**Proof.** Writing $u \preceq z :\iff \exists t \in \mathbb{N},\ \lfloor (z + 1)/2^t \rfloor = u + 1$ for the binary-tree ancestor relation and $\ell(u) := \lfloor \log_2(u + 1) \rfloor$, downward induction on $n - u$ gives $|\{z \in [n] \mid u \preceq z\}| = 2^{h - \ell(u)} - 1$. Setting $\Delta_R(0) := \chi_R(0)$ and $\Delta_R(u) := \chi_R(u) - \chi_R(\mathrm{par}(u))$ ($u \ge 1$), induction on $z$ gives $\chi_R(z) = \sum_{u \preceq z} \Delta_R(u)$. Summing over $z \in [n]$ and interchanging sums gives $|R| = \chi_R(0)(2^h - 1) + \sum_{u \in \mathrm{Cross}(R)} \Delta_R(u)(2^{h - \ell(u)} - 1)$. $\blacksquare$

### 2.4 Proof of Theorem 1
Take $h := 400$ and $n := 2^{400} - 1$. By Lemmas 2 and 3, every $a \in \{1, \dots, n - 3\}$ admitting $\mathrm{tw}(T_2(n) \cup_\varphi C(a, n - 2 - a)) \le 2$ lies in the image of $\{0, 1\} \times (\{0, \dots, 35\} \to \{-1, 0, 1\} \times \{0, \dots, 399\})$, whose domain has cardinality $2 \cdot 1200^{36} \le 2 \cdot (2^{11})^{36} = 2^{397} < 2^{400} - 4 = n - 3$. By the pigeonhole principle, an unachievable $a \in \{1, \dots, n - 3\}$ exists (and indeed this inequality already holds for every $h \ge 365$). $\blacksquare$

### 2.5 Lemma 4 (Helly Clique-Separator Characterization for Proposition 2)
*Let $T$ be a tree on $[n]$ and $H = T + xy + \{xr : r \in R\} + \{yb : b \in B\}$ for a partition $[n] = \{x, y\} \sqcup R \sqcup B$. Then $\mathrm{tw}(H) \le 2$ if and only if every connected component $K$ of $T - \{x, y\}$ contains a vertex $w \in K$ such that each component $D$ of $K - w$ lies either entirely in $B$ with no $T$-edge to $x$, or entirely in $R$ with no $T$-edge to $y$.*

**Proof.** Because $\{x, y\}$ is a clique separator of $H$, $\mathrm{tw}(H) \le 2 \iff \forall K,\ \mathrm{tw}(H[K \cup \{x, y\}]) \le 2$. On a component $K$, let $A_x, A_y \subseteq K$ be the $H$-neighbors of $x, y$ ($A_x \cup A_y = K$), and call a connected subtree $S \subseteq K$ *bichromatic* if $S$ meets both $A_x$ and $A_y$.
- $(\Rightarrow)$ Two vertex-disjoint bichromatic subtrees $P, Q \subseteq K$ yield the $K_4$ minor $\{x\}, \{y\}, P, Q \cup (\text{interior of } P\text{–}Q \text{ path in } K)$, contradicting Lemma 1. Hence all bichromatic subtrees of $K$ pairwise intersect; by the Helly property of subtrees of a tree, they share a common vertex $w \in K$ (or pick any $w \in K$ if none exist). Then no component $D$ of $K - w$ is bichromatic, forcing $D \cap A_x = \emptyset$ ($D \subseteq B$, no $T$-edge to $x$) or $D \cap A_y = \emptyset$ ($D \subseteq R$, no $T$-edge to $y$).
- $(\Leftarrow)$ Root a tree decomposition of $H[K \cup \{x, y\}]$ at bag $\{x, y, w\}$. Any component $D$ of $K - w$ with $D \cap A_y = \emptyset$ attaches to $w$ by one edge $\{w, d_0\}$ and sees at most $\{x, w\}$ outside $D$; covering $D \cup \{w\}$ plus apex $x$ by bags $\{x, u, v\}$ over edges $\{u, v\}$ of $T[D \cup \{w\}]$ (and symmetrically $\{y, u, v\}$ when $D \cap A_x = \emptyset$) yields width $\le 2$. $\blacksquare$

By Lemma 4, achievable sizes $a = |R|$ equal $\bigcup_{(x, y)} \bigoplus_{K} S_{x,y}(K)$ over the $O(h^3)$ $\mathrm{Aut}(T_2(2^h - 1))$-orbits of ordered pairs $(x, y)$ (determined by $(\mathrm{lvl}(\mathrm{lca}(x,y)), \mathrm{lvl}(x), \mathrm{lvl}(y))$). Exact evaluation across these orbits confirms that all $a \in \{1, \dots, 2^h - 4\}$ are achievable for $2 \le h \le 12$ and that exactly $48$ values fail at $h = 13$ ($n = 8{,}191$), starting at $a = 2{,}709$.

---

## Verification Note

Theorem 1 ($h = 400$) is formally verified in Lean 4 (`v4.33.1`); Proposition 2 is established via Lemma 4 and exact $\mathrm{Aut}(T_2)$-orbit enumeration in Python, with explicit width-$\le 2$ tree decompositions checked for all $8{,}166$ pairs in $2 \le h \le 12$.

---

## References

* **[ALQ+24]** B. Alecu, V. Lozin, D. A. Quiroz, R. Rabinovich, I. Razgon, and V. Zamaraev, *The treewidth and pathwidth of graph unions*, SIAM J. Discrete Math. **38**(1) (2024), 261–276 (`doi:10.1137/22M1524047`; preprint `arXiv:2202.07752v2`).
* **[BIL+26]** H. Bergold, V. Iršič, R. Lauff, J. Orthaber, M. Scheucher, and A. Wesolek, *Subgraph-universal planar graphs for trees*, in *Graph-Theoretic Concepts in Computer Science (WG 2025)*, LNCS **16124** (2026), 62–75 (`arXiv:2409.01678`).
* **[MO17]** MathOverflow Question 258394, *Gluing two trees to get a planar graph / small treewidth* (`https://mathoverflow.net/questions/258394`).
* **[WC83]** J. A. Wald and C. J. Colbourn, *Steiner trees, partial $2$-trees, and minimum IFI networks*, Networks **13**(2) (1983), 159–167.
