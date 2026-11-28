#!/usr/bin/env python3
"""
Exact integer verification of Proposition 2 (`NOTE.md`):
  - For every 2 <= h <= 12 (n = 2^h - 1 <= 4,095), every double star C(a, n - 2 - a) glues with
    the perfect binary tree T_2(2^h - 1) to treewidth <= 2 (all 8,166 graph witnesses re-checked).
  - At h = 13 (n = 8,191), exactly 48 leaf-splits a in {1, ..., 8,188} (smallest a = 2,709)
    admit no treewidth <= 2 gluing with T_2(8,191), via Lemma 4 (Helly clique-separator characterization)
    and Aut(T_2)-orbit reduction.

Usage:
  python3 scripts/verify_h13_threshold.py
"""
import argparse
import itertools
import json
import random
import sys
import time


# ----------------------------------------------------------------------------------------------
# [A] three independent exact tests for treewidth <= 2
# ----------------------------------------------------------------------------------------------
def tw_le2(n, edges):
    """Arnborg-Proskurowski reduction: repeatedly delete a vertex of degree <= 2 and join its
    neighbours.  The graph has treewidth <= 2 iff this empties it."""
    adj = [set() for _ in range(n)]
    for a, b in edges:
        if a != b:
            adj[a].add(b)
            adj[b].add(a)
    alive = n
    removed = bytearray(n)
    stack = [v for v in range(n) if len(adj[v]) <= 2]
    while stack:
        v = stack.pop()
        if removed[v] or len(adj[v]) > 2:
            continue
        removed[v] = 1
        alive -= 1
        nb = list(adj[v])
        for u in nb:
            adj[u].discard(v)
        if len(nb) == 2:
            a, b = nb
            adj[a].add(b)
            adj[b].add(a)
        for u in nb:
            if len(adj[u]) <= 2:
                stack.append(u)
        adj[v] = set()
    return alive == 0


def tw_le2_by_orderings(n, edges):
    """Definition-level test: exists an elimination ordering with <= 2 neighbours at each step."""
    base = [set() for _ in range(n)]
    for a, b in edges:
        base[a].add(b)
        base[b].add(a)
    for perm in itertools.permutations(range(n)):
        adj = [set(s) for s in base]
        ok = True
        for v in perm:
            nb = list(adj[v])
            if len(nb) > 2:
                ok = False
                break
            for u in nb:
                adj[u].discard(v)
            for i in range(len(nb)):
                for j in range(i + 1, len(nb)):
                    adj[nb[i]].add(nb[j])
                    adj[nb[j]].add(nb[i])
            adj[v] = set()
        if ok:
            return True
    return False


def has_k4_minor(n, edges):
    """Brute force over all maps V -> {branch 0..3, unused}: 4 disjoint nonempty connected
    pairwise-adjacent branch sets (exactly the hypothesis of Lemma 1 in PROOF.md)."""
    nb = [0] * n
    for a, b in edges:
        nb[a] |= 1 << b
        nb[b] |= 1 << a

    def connected(mask):
        start = mask & -mask
        seen = start
        frontier = start
        while frontier:
            v = frontier.bit_length() - 1
            frontier &= ~(1 << v)
            new = nb[v] & mask & ~seen
            seen |= new
            frontier |= new
        return seen == mask

    def nbhd(mask):
        out = 0
        m = mask
        while m:
            v = m.bit_length() - 1
            m &= ~(1 << v)
            out |= nb[v]
        return out

    for lab in itertools.product(range(5), repeat=n):
        sets = [0, 0, 0, 0]
        for v, l in enumerate(lab):
            if l < 4:
                sets[l] |= 1 << v
        if not all(sets):
            continue
        if not all(connected(s) for s in sets):
            continue
        if all(nbhd(sets[i]) & sets[j] for i in range(4) for j in range(i + 1, 4)):
            return True
    return False


def check_A():
    tot = 0
    for n in range(1, 6):
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        for mask in range(1 << len(pairs)):
            edges = [pairs[k] for k in range(len(pairs)) if mask >> k & 1]
            r1 = tw_le2(n, edges)
            r2 = tw_le2_by_orderings(n, edges)
            r3 = (not has_k4_minor(n, edges)) if len(edges) >= 6 else True
            assert r1 == r2 == r3, (n, edges, r1, r2, r3)
            tot += 1
    return tot


# ----------------------------------------------------------------------------------------------
# small non-isomorphic trees (leaf-extension + AHU canonical form)
# ----------------------------------------------------------------------------------------------
def _canon(n, adj):
    deg = [len(a) for a in adj]
    layer = [v for v in range(n) if deg[v] <= 1]
    left = n
    d = deg[:]
    while left > 2:
        left -= len(layer)
        nxt = []
        for v in layer:
            for u in adj[v]:
                d[u] -= 1
                if d[u] == 1:
                    nxt.append(u)
        layer = nxt
    best = None
    for c in layer:
        def enc(v, p):
            return "(" + "".join(sorted(enc(u, v) for u in adj[v] if u != p)) + ")"
        s = enc(c, -1)
        if best is None or s < best:
            best = s
    return best


def all_trees(n):
    """All non-isomorphic trees on n vertices as adjacency lists."""
    cur = {"()": [[]]}
    for m in range(2, n + 1):
        nxt = {}
        for adj in cur.values():
            for v in range(m - 1):
                a2 = [list(x) for x in adj] + [[v]]
                a2[v].append(m - 1)
                key = _canon(m, a2)
                if key not in nxt:
                    nxt[key] = a2
        cur = nxt
    return list(cur.values())


# ----------------------------------------------------------------------------------------------
# Lemma (E): direct predicate (BFS only, obviously-correct code path)
# ----------------------------------------------------------------------------------------------
def glued_edges(n, adj, x, y, Rset):
    edges = [(u, v) for u in range(n) for v in adj[u] if u < v]
    edges.append((x, y))
    for v in range(n):
        if v != x and v != y:
            edges.append((v, x) if v in Rset else (v, y))
    return edges


def predicate_E(n, adj, x, y, Rset):
    seen = [False] * n
    seen[x] = seen[y] = True
    for s in range(n):
        if seen[s]:
            continue
        comp = [s]
        seen[s] = True
        for v in comp:
            for u in adj[v]:
                if not seen[u]:
                    seen[u] = True
                    comp.append(u)
        cset = set(comp)
        good_w = False
        for w in comp:
            ok = True
            done = {w}
            for s2 in comp:
                if s2 in done:
                    continue
                D = [s2]
                done.add(s2)
                for v in D:
                    for u in adj[v]:
                        if u in cset and u not in done:
                            done.add(u)
                            D.append(u)
                touches_x = any(x in adj[v] for v in D)
                touches_y = any(y in adj[v] for v in D)
                all_R = all(v in Rset for v in D)
                all_B = all(v not in Rset for v in D)
                if not ((all_B and not touches_x) or (all_R and not touches_y)):
                    ok = False
                    break
            if ok:
                good_w = True
                break
        if not good_w:
            return False
    return True


# ----------------------------------------------------------------------------------------------
# Sumset formula: exact size sets with witnesses (second, independent code path: rooted DFS)
# ----------------------------------------------------------------------------------------------
class PairData:
    """All data for one ordered pair (x, y) of a tree given by adjacency lists."""
    __slots__ = ("n", "x", "y", "comps", "mask", "prefix")

    def __init__(self, n, adj, x, y, want_witness=True):
        self.n, self.x, self.y = n, x, y
        seen = bytearray(n)
        seen[x] = seen[y] = 1
        comps = []
        for s in range(n):
            if seen[s]:
                continue
            order = []
            par = {s: -1}
            stack = [s]
            seen[s] = 1
            while stack:
                v = stack.pop()
                order.append(v)
                for u in adj[v]:
                    if not seen[u]:
                        seen[u] = 1
                        par[u] = v
                        stack.append(u)
            pos = {v: i for i, v in enumerate(order)}
            size = dict.fromkeys(order, 1)
            for v in reversed(order):
                p = par[v]
                if p != -1:
                    size[p] += size[v]
            tx = [u for u in adj[x] if u in pos]
            ty = [u for u in adj[y] if u in pos]
            assert len(tx) <= 1 and len(ty) <= 1          # T is a tree
            assert tx or ty                               # T is connected
            ptx = pos[tx[0]] if tx else -1
            pty = pos[ty[0]] if ty else -1
            ksz = len(order)
            values = {}                                   # value -> (w, colours, w_in_R)
            for w in order:
                pw = pos[w]
                parts = []                                # (size, touches_x, touches_y)
                for c in adj[w]:
                    if c == x or c == y or c == par[w]:
                        continue
                    pc = pos[c]
                    sc = size[c]
                    parts.append((sc, pc <= ptx < pc + sc, pc <= pty < pc + sc))
                if par[w] != -1:
                    sw = size[w]
                    parts.append((ksz - sw,
                                  ptx != -1 and not (pw <= ptx < pw + sw),
                                  pty != -1 and not (pw <= pty < pw + sw)))
                sums = [(0, ())]
                for sz, t_x, t_y in parts:
                    opts = []
                    if not t_x:
                        opts.append((0, 0))               # all-B
                    if not t_y:
                        opts.append((sz, 1))              # all-R
                    sums = [(s0 + o, col + (bit,)) for s0, col in sums for o, bit in opts]
                    if not sums:
                        break
                for s0, col in sums:
                    for wbit in (0, 1):
                        if s0 + wbit not in values:
                            values[s0 + wbit] = (w, col, wbit)
            comps.append((order, par, pos, size, values))
        self.comps = comps
        prefix = [1]
        for comp in comps:
            acc = 0
            base = prefix[-1]
            for val in comp[4]:
                acc |= base << val
            prefix.append(acc)
        self.prefix = prefix
        self.mask = prefix[-1]

    def witness(self, adj, a):
        """Explicit R with |R| = a satisfying Lemma (E) for this (x, y)."""
        assert self.mask >> a & 1
        R = set()
        rem = a
        for i in range(len(self.comps) - 1, -1, -1):
            order, par, pos, size, values = self.comps[i]
            base = self.prefix[i]
            pick = None
            for val in values:
                if val <= rem and base >> (rem - val) & 1:
                    pick = val
                    break
            assert pick is not None
            rem -= pick
            w, col, wbit = values[pick]
            if wbit:
                R.add(w)
            k = 0
            for c in adj[w]:
                if c == self.x or c == self.y or c == par[w]:
                    continue
                if col[k]:
                    R.update(order[pos[c]:pos[c] + size[c]])
                k += 1
            if par[w] != -1:
                if col[k]:
                    R.update(order[:pos[w]])
                    R.update(order[pos[w] + size[w]:])
                k += 1
            assert k == len(col)
        assert rem == 0 and len(R) == a
        return R


def check_B(nmax):
    """Lemma (E) and the sumset formula against brute force on all small trees."""
    stats = {}
    for n in range(2, nmax + 1):
        cases = 0
        for adj in all_trees(n):
            for x in range(n):
                for y in range(n):
                    if x == y:
                        continue
                    rest = [v for v in range(n) if v != x and v != y]
                    pd = PairData(n, adj, x, y)
                    brute_sizes = 0
                    for m in range(1 << len(rest)):
                        Rset = {rest[i] for i in range(len(rest)) if m >> i & 1}
                        t = tw_le2(n, glued_edges(n, adj, x, y, Rset))
                        e = predicate_E(n, adj, x, y, Rset)
                        assert t == e, ("LEMMA (E) FAILS", n, adj, x, y, sorted(Rset), t, e)
                        if t:
                            brute_sizes |= 1 << len(Rset)
                        cases += 1
                    assert brute_sizes == pd.mask, ("SUMSET FORMULA FAILS", n, adj, x, y)
                    a = 0
                    mm = pd.mask
                    while mm:
                        if mm & 1:
                            Rw = pd.witness(adj, a)
                            assert tw_le2(n, glued_edges(n, adj, x, y, Rw))
                        mm >>= 1
                        a += 1
        stats[n] = cases
    return stats


def check_B_random(trials, nlo, nhi, seed=20261128):
    """Same as [B] on random labelled trees with random R (larger n, sampled)."""
    rng = random.Random(seed)
    cases = 0
    for _ in range(trials):
        n = rng.randint(nlo, nhi)
        adj = [[] for _ in range(n)]
        for v in range(1, n):
            p = rng.randrange(v) if rng.random() < 0.5 else max(0, v - 1 - rng.randrange(3))
            adj[v].append(p)
            adj[p].append(v)
        x, y = rng.sample(range(n), 2)
        pd = PairData(n, adj, x, y)
        rest = [v for v in range(n) if v != x and v != y]
        for _ in range(40):
            mode = rng.random()
            if mode < 0.5:
                Rset = {v for v in rest if rng.random() < 0.5}
            else:                                       # structured: a witness, maybe perturbed
                avail = [a for a in range(n - 1) if pd.mask >> a & 1]
                Rset = set(pd.witness(adj, rng.choice(avail)))
                if mode < 0.75:
                    v = rng.choice(rest)
                    Rset ^= {v}
            t = tw_le2(n, glued_edges(n, adj, x, y, Rset))
            e = predicate_E(n, adj, x, y, Rset)
            assert t == e, ("LEMMA (E) FAILS (random)", n, adj, x, y, sorted(Rset), t, e)
            if t:
                assert pd.mask >> len(Rset) & 1
            cases += 1
    return cases


# ----------------------------------------------------------------------------------------------
# perfect binary tree T_2(2^h - 1), heap-indexed exactly as `binTree` in Proof.lean
# (vertices 0..n-1, parent(k) = (k-1)//2)
# ----------------------------------------------------------------------------------------------
def bin_tree(h):
    n = (1 << h) - 1
    adj = [[] for _ in range(n)]
    for v in range(1, n):
        p = (v - 1) >> 1
        adj[v].append(p)
        adj[p].append(v)
    return n, adj


def level(v):
    return (v + 1).bit_length() - 1


def leftmost(v, depth):
    """Leftmost descendant of v at `depth` levels below v."""
    return ((v + 1) << depth) - 1


def orbit_key(x, y):
    a, b = x, y
    while a != b:
        if a > b:
            a = (a - 1) >> 1
        else:
            b = (b - 1) >> 1
    d0 = level(a)
    return (d0, level(x) - d0, level(y) - d0)


def orbit_reps(h):
    """One ORDERED pair (x, y) per Aut(T_2(2^h-1))-orbit of ordered pairs of distinct vertices.
    The orbit of (x, y) is determined by (level(lca), level(x)-level(lca), level(y)-level(lca)):
    Aut is the iterated wreath product of Z_2, transitive on each level; the stabiliser of the
    lca u acts on the two child subtrees of u as Aut x Aut together with the swap."""
    reps = {}
    for d0 in range(h):
        u0 = leftmost(0, d0)
        room = h - 1 - d0
        for l in range(1, room + 1):
            reps[(d0, 0, l)] = (u0, leftmost(u0, l))
            reps[(d0, l, 0)] = (leftmost(u0, l), u0)
        for l1 in range(1, room + 1):
            for l2 in range(1, room + 1):
                reps[(d0, l1, l2)] = (leftmost(2 * u0 + 1, l1 - 1), leftmost(2 * u0 + 2, l2 - 1))
    for key, (x, y) in reps.items():
        assert orbit_key(x, y) == key
    return reps


def check_C(hmax_orbit):
    """Every ordered pair has the same size set as its orbit representative."""
    out = {}
    for h in range(2, hmax_orbit + 1):
        n, adj = bin_tree(h)
        reps = orbit_reps(h)
        rep_mask = {k: PairData(n, adj, x, y, want_witness=False).mask for k, (x, y) in reps.items()}
        keys = set()
        for x in range(n):
            for y in range(n):
                if x == y:
                    continue
                k = orbit_key(x, y)
                keys.add(k)
                assert PairData(n, adj, x, y, want_witness=False).mask == rep_mask[k], (h, x, y, k)
        assert keys == set(reps), (h, "orbit keys do not match representatives")
        out[h] = (n * (n - 1), len(reps))
    return out


def solve_h(h, verify_witnesses=True):
    n, adj = bin_tree(h)
    reps = orbit_reps(h)
    covered = 0
    witnessed = 0
    first_wit = {}
    for key in sorted(reps):
        x, y = reps[key]
        pd = PairData(n, adj, x, y)
        new = pd.mask & ~covered
        covered |= pd.mask
        a = 0
        while new:
            if new & 1:
                first_wit[a] = key
                if verify_witnesses:
                    R = pd.witness(adj, a)
                    assert len(R) == a and x not in R and y not in R
                    assert tw_le2(n, glued_edges(n, adj, x, y, R)), ("WITNESS FAILS", h, a, x, y)
                    witnessed += 1
            new >>= 1
            a += 1
    assert covered >> (n - 1) == 0                         # sizes live in [0, n-2]
    full = (1 << (n - 1)) - 1
    # symmetry a <-> n-2-a (swap the two spine vertices): sanity check on the ordered-orbit union
    rev = int(bin(covered | (1 << (n - 1)))[3:][::-1], 2) if n >= 2 else covered
    assert rev == covered, (h, "achievable set is not symmetric under a <-> n-2-a")
    missing = [a for a in range(n - 1) if not covered >> a & 1]
    return n, len(reps), missing, witnessed, covered == full


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--hmax", type=int, default=13)
    ap.add_argument("--nmax-e", type=int, default=9)
    ap.add_argument("--hmax-orbit", type=int, default=7)
    ap.add_argument("--no-witness", action="store_true")
    args = ap.parse_args()
    summary = {}
    t0 = time.time()

    tot = check_A()
    print(f"[A] tw_le2 == elimination-orderings == no-K4-minor on all {tot} graphs with <= 5 vertices "
          f"({time.time() - t0:.1f}s)", flush=True)
    summary["A_graphs"] = tot

    t1 = time.time()
    st = check_B(args.nmax_e)
    print(f"[B] Lemma (E) == brute-force tw_le2, and sumset formula == brute-force size set, on ALL "
          f"trees n <= {args.nmax_e}: cases per n = {st} ({time.time() - t1:.1f}s)", flush=True)
    summary["B_cases"] = st
    t1 = time.time()
    rc = check_B_random(1500, 10, 16)
    print(f"[B'] Lemma (E) on {rc} random (tree, x, y, R) configurations with 10 <= n <= 16 "
          f"({time.time() - t1:.1f}s)", flush=True)
    summary["B_random_cases"] = rc

    t1 = time.time()
    oc = check_C(args.hmax_orbit)
    print(f"[C] orbit reduction exact for h <= {args.hmax_orbit}: (ordered pairs, orbit reps) per h = {oc} "
          f"({time.time() - t1:.1f}s)", flush=True)
    summary["C_orbits"] = {str(k): v for k, v in oc.items()}

    summary["D"] = {}
    for h in range(2, args.hmax + 1):
        t1 = time.time()
        n, nreps, missing, witnessed, full = solve_h(h, verify_witnesses=not args.no_witness)
        proper_missing = [a for a in missing if 1 <= a <= n - 3]
        print(f"[D] h={h:2d} n={n:5d} orbit-reps={nreps:4d} achievable={n - 1 - len(missing)}/{n - 1} "
              f"witnesses re-verified by tw_le2={witnessed} MISSING={len(missing)} "
              f"{missing[:60]} ({time.time() - t1:.1f}s)", flush=True)
        summary["D"][str(h)] = {"n": n, "orbit_reps": nreps, "missing": missing,
                                "witnesses_verified": witnessed, "all_achievable": full,
                                "proper_double_star_missing": proper_missing}
        if h <= 12:
            assert full, f"h={h}: some double star does NOT glue -- contradicts PROOF.md"
    if args.hmax >= 13:
        m13 = summary["D"]["13"]["missing"]
        verdict = (2709 in m13) and (5480 in m13)
        summary["C(2709,5480)_unglueable_with_T2(8191)"] = verdict
        summary["h13_missing_count"] = len(m13)
        summary["h13_min_missing"] = min(m13) if m13 else None
        print(f"VERDICT h=13: a=2709 missing: {2709 in m13}; a=5480 missing: {5480 in m13}; "
              f"#missing={len(m13)}; min missing={min(m13) if m13 else None}; "
              f"2709 = 0b{2709:013b}", flush=True)
    print("SUMMARY_JSON " + json.dumps(summary), flush=True)
    print(f"total {time.time() - t0:.1f}s", flush=True)


if __name__ == "__main__":
    main()
