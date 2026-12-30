#!/usr/bin/env python3
"""Exact checks of the lemmas in PROOF.md.

Standard library only, Python 3.10 or newer; all arithmetic is in integers and fractions. The proof does not depend
on this script. It tests:

  1. Flats of cycle matroids are the partitions into connected blocks (closure computation
     against a recursive count of partitions).
  2. Lemma 1: both bounds for the graphs G(F, s), with F small.
  3. Lemma 2 for every subset T when p = 2, 3, in both directions.
  4. The two building blocks and the edge count of F(m, p).
  5. I(F(m, p)) computed exactly for p = 2, m = 2, 3. This also shows that "p large" is needed
     in Lemma 3.
  6. Lemma 4, by computing all flats of M(F, A) over a prime field.
  7. The independence numbers of joins of cliques used for Theorem 2.
  8. The inequalities in the proof of Theorem 1, with explicit p and s, for m = 2, 3, 5: a
     certificate that these particular graphs have m peaks, given Lemmas 1 and 2. It uses the
     radius r = floor(p^2 / (1000 m)) and a sharper variance bound than the written proof, which
     takes r = ceil(p^(15/8)); both choices work.
  9. The remark on binary matroids: six binary lifts of a theta graph give a simple binary
     matroid with 5695 elements whose flat counts are not unimodal.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import comb, isqrt


def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b


# ---------------------------------------------------------------- graphs

def gadget(n, edges, s):
    """G(F, s): apex 0, then the vertices of F, then the subdividing vertices."""
    ed = [(0, v + 1) for v in range(n)]
    size = n + 1
    for u, v in edges:
        for _ in range(s):
            ed += [(u + 1, size), (v + 1, size)]
            size += 1
    return size, ed


def connected_partitions(size, ed):
    """W[k] = number of partitions into size - k connected blocks."""
    adj = [0] * size
    for a, b in ed:
        adj[a] |= 1 << b
        adj[b] |= 1 << a

    def blocks(rest):
        """Connected subsets of `rest` containing its lowest vertex, each once."""
        stack = [(rest & -rest, 0)]
        while stack:
            block, excluded = stack.pop()
            yield block
            frontier = 0
            for v in bits(block):
                frontier |= adj[v]
            for v in bits(frontier & rest & ~block & ~excluded):
                stack.append((block | 1 << v, excluded))
                excluded |= 1 << v

    @lru_cache(None)
    def count(rest):
        if not rest:
            return (1,)
        res = [0] * rest.bit_count()
        for block in blocks(rest):
            r = block.bit_count() - 1
            for i, c in enumerate(count(rest & ~block)):
                res[i + r] += c
        return tuple(res)

    return list(count((1 << size) - 1))


def closed_edge_sets(size, ed):
    """W[k] from the definition: edge sets F such that no other edge lies in the closure."""
    res = [0] * size
    for mask in range(1 << len(ed)):
        comp = list(range(size))
        rank = 0
        for i in bits(mask):
            a, b = comp[ed[i][0]], comp[ed[i][1]]
            if a != b:
                rank += 1
                comp = [a if c == b else c for c in comp]
        if all(mask >> i & 1 or comp[a] != comp[b] for i, (a, b) in enumerate(ed)):
            res[rank] += 1
    return trim(res)


def trim(c):
    c = list(c)
    while len(c) > 1 and not c[-1]:
        c.pop()
    return c


def independent_counts(n, edges):
    adj = [0] * n
    for a, b in edges:
        adj[a] |= 1 << b
        adj[b] |= 1 << a

    @lru_cache(None)
    def poly(rest):
        if not rest:
            return (1,)
        part = rest & -rest
        while True:
            more = part
            for v in bits(part):
                more |= adj[v] & rest
            if more == part:
                break
            part = more
        if part != rest:
            return tuple(mul(poly(part), poly(rest & ~part)))
        v = max(bits(rest), key=lambda w: (adj[w] & rest).bit_count())
        a = poly(rest & ~(1 << v))
        b = (0,) + poly(rest & ~(1 << v) & ~adj[v])
        m = max(len(a), len(b))
        return tuple((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(m))

    return trim(poly((1 << n) - 1))


def mul(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] += a * b
    return r


SMALL = {
    "edge": (2, [(0, 1)]),
    "path": (3, [(0, 1), (1, 2)]),
    "triangle": (3, [(0, 1), (1, 2), (0, 2)]),
    "star": (4, [(0, 1), (0, 2), (0, 3)]),
    "matching": (4, [(0, 1), (2, 3)]),
    "4-cycle": (4, [(0, 1), (1, 2), (2, 3), (3, 0)]),
}


def check_flats():
    graphs = [gadget(*SMALL[name], s) for name, s in [("edge", 2), ("edge", 4), ("path", 2), ("triangle", 1)]]
    graphs += [(5, list(combinations(range(5), 2))), (6, [(i, (i + 1) % 6) for i in range(6)] + [(0, 3)])]
    for size, ed in graphs:
        assert closed_edge_sets(size, ed) == trim(connected_partitions(size, ed))
    return f"{len(graphs)} graphs"


def check_lemma1():
    cases = [("edge", 1), ("edge", 6), ("path", 3), ("triangle", 1), ("triangle", 3),
             ("matching", 3), ("star", 3), ("4-cycle", 2)]
    for name, s in cases:
        n, edges = SMALL[name]
        W = connected_partitions(*gadget(n, edges, s))
        ind = independent_counts(n, edges)
        low = ind
        for _ in range(s * len(edges)):
            low = mul(low, [1, 2])
        low += [0] * (len(W) - len(low))
        assert len(low) == len(W) and all(a >= b for a, b in zip(W, low))
        d = Q(2, 3) ** s
        assert sum(W) <= 3 ** (s * len(edges)) * sum(ind) * (1 + d) ** (n + len(edges))
    return f"{len(cases)} pairs (F, s)"


# ---------------------------------------------------------------- the auxiliary graph

STAR = [(0, 1), (0, 2), (0, 3)]
MATCHING = [(0, 1), (2, 3)]


def relation(p):
    """rel[x] = mask of the y with x ~ y, for x = (u, v), y = (a, b), v = a u + b."""
    pts = list(product(range(p), repeat=2))
    return [sum(1 << j for j, (a, b) in enumerate(pts) if v == (a * u + b) % p) for u, v in pts]


def transpose(rel):
    return [sum(1 << x for x in range(len(rel)) if rel[x] >> y & 1) for y in range(len(rel))]


def check_lemma2():
    total = 0
    for p in (2, 3):
        rel = relation(p)
        for r in (rel, transpose(rel)):
            assert all(z.bit_count() == p for z in r)
            for T in range(1 << p * p):
                N = 0
                for x in bits(T):
                    N |= r[x]
                assert N.bit_count() * (T.bit_count() + p) >= T.bit_count() * p * p
                total += 1
    return f"{total} subsets"


def auxiliary(m, p):
    rel = relation(p)
    n = p * p

    def at(i, x, j, c):
        return ((i * n + x) * m + j) * 4 + c

    edges = [(at(i, x, j, a), at(i, x, j, b)) for i in range(m) for x in range(n) for j in range(m)
             for a, b in (STAR if j <= i else MATCHING)]
    edges += [(at(i, x, j, c), at(k, y, l, d)) for i in range(m) for k in range(i + 1, m)
              for x in range(n) for y in bits(rel[x])
              for j in range(m) for c in range(4) for l in range(m) for d in range(4)]
    return 4 * m * m * n, edges


def edge_count(m, p):
    twice = m * (5 * m + 1) * p**2 + 16 * m**3 * (m - 1) * p**3
    assert twice % 2 == 0
    return twice // 2


def check_blocks():
    assert independent_counts(4, STAR) == [1, 4, 3, 1]
    assert independent_counts(4, MATCHING) == [1, 4, 4]
    for poly, mean in ([1, 4, 3, 1], Q(13, 9)), ([1, 4, 4], Q(12, 9)):
        assert sum(poly) == 9 and Q(sum(k * c for k, c in enumerate(poly)), 9) == mean
    for m, p in (2, 2), (2, 3), (3, 2), (3, 3):
        n, edges = auxiliary(m, p)
        assert len(set(edges)) == len(edges) == edge_count(m, p) <= 11 * m**4 * p**3
        assert n == 4 * m**2 * p**2
    return "9 independent sets each, means 13/9 and 12/9"


def total_independent(m, p):
    """I(F(m, p)), summing over the sets of sites met on each side. Every pair i < i' uses the
    same relation, so it is enough to remember which sites y have no chosen neighbour x so far."""
    rel = relation(p)
    hood = []
    for T in range(1 << p * p):
        N = 0
        for x in bits(T):
            N |= rel[x]
        hood.append(N)
    w = 9**m - 1

    @lru_cache(None)
    def rec(side, allowed):
        if side == m - 1:
            return (w + 1) ** allowed.bit_count()
        res, T = 0, allowed
        while True:
            res += w ** T.bit_count() * rec(side + 1, allowed & ~hood[T])
            if not T:
                return res
            T = (T - 1) & allowed

    return rec(0, (1 << p * p) - 1)


def check_lemma3():
    out = []
    # m = 2 against a direct count that does not use sites
    direct = sum(independent_counts(*auxiliary(2, 2)))
    for m in 2, 3:
        ratio = Q(total_independent(m, 2), 9 ** (m * 4))
        if m == 2:
            assert direct == total_independent(2, 2)
        assert ratio >= 1
        assert (ratio > 3 * m) == (m == 3)  # the bound of Lemma 3 fails for p = 2, m = 3
        out.append(f"I/Q^n = {float(ratio):.4f} for m = {m}")
    return "p = 2: " + ", ".join(out)


# ---------------------------------------------------------------- Theorem 2

def vector_flats(n, edges, s, q):
    """Whitney numbers of M(F, A) over F_q with |A| = s, by closing sets of vectors."""
    d = n + len(edges)
    els = []
    for v in range(n):
        els.append([int(i == v) for i in range(d)])
    for j, (u, v) in enumerate(edges):
        for a in range(s):
            els.append([a if i in (u, v) else int(i == n + j) for i in range(d)])

    def reduce(basis, vec):
        vec = list(vec)
        for piv, b in basis:
            if vec[piv]:
                c = vec[piv]
                vec = [(x - c * y) % q for x, y in zip(vec, b)]
        return vec

    levels = [{frozenset(): ()}]
    while levels[-1]:
        nxt = {}
        for flat, basis in levels[-1].items():
            seen = set(flat)
            for e, vec in enumerate(els):
                if e in seen:
                    continue
                r = reduce(basis, vec)
                piv = next(i for i, x in enumerate(r) if x)
                inv = pow(r[piv], -1, q)
                r = [x * inv % q for x in r]
                new = tuple((i, tuple((x - b[piv] * y) % q for x, y in zip(b, r))) for i, b in basis)
                new += ((piv, tuple(r)),)
                closed = frozenset(i for i, w in enumerate(els) if not any(reduce(new, w)))
                seen |= closed
                nxt[closed] = new
        levels.append(nxt)
    return [len(x) for x in levels[:-1]]


def check_lemma4():
    cases = [("edge", 2, 2), ("edge", 5, 5), ("edge", 7, 11), ("path", 3, 3), ("path", 5, 7),
             ("triangle", 2, 3), ("triangle", 3, 5), ("star", 3, 5), ("matching", 3, 3)]
    for name, s, q in cases:
        n, edges = SMALL[name]
        W = vector_flats(n, edges, s, q)
        ind = independent_counts(n, edges) + [0] * n
        N = len(edges)
        assert len(W) == n + N + 1
        for k in range(n + 1):
            assert 0 <= W[N + k] - s**N * ind[k] <= 2**n * 3**N * s ** (N - 1)
    return f"{len(cases)} triples (F, s, q)"


def check_joins():
    count = 0
    for sizes in product(range(1, 4), repeat=3):
        parts, edges, n = [], [], 0
        for a, size in enumerate(sizes, 1):
            part = []
            for _ in range(a):
                clique = range(n, n + size)
                edges += combinations(clique, 2)
                part += clique
                n += size
            parts.append(part)
        for A, B in combinations(parts, 2):
            edges += product(A, B)
        ind = independent_counts(n, edges)
        want = [1] + [sum(comb(a, k) * sizes[a - 1] ** k for a in range(k, 4)) for k in (1, 2, 3)]
        assert ind == want
        count += 1
    return f"{count} joins"


# ---------------------------------------------------------------- explicit parameters

def certificate(m, p):
    """Check every inequality in the proof of Theorem 1 for s = floor(sqrt p). p is prime."""
    s, n, E, V = isqrt(p), p * p, edge_count(m, p), 4 * m * m * p * p
    # (1 + d)^M <= 1 / (1 - M d) <= 2 when M d <= 1/2, for d = (2/3)^s. Since (3/2)^s >= 2^(s/2):
    assert (2 * (V + E)).bit_length() <= s // 2
    # Case A of Lemma 3: 2 * 9^(1/4) <= 9, that is 2^4 * 9 <= 9^4.
    assert 2**4 * 9 <= 9**4
    # Case B: 2 (n Q)^m <= Q^(p / 4m). Compare logarithms to base 9, rounding against us.
    log9_n = (n.bit_length() + 2) // 3  # 8^c <= 9^c and n < 2^bits
    assert 1 + m * (log9_n + m) <= p // (4 * m) * m
    # Chebyshev: variance at most 9 m n for the sizes and 2 s E / 9 for the colours.
    r = n // (1000 * m)
    assert 2 * (9 * m * n + Q(2 * s * E, 9)) <= r * r
    # Pigeonhole: more than 12 m (2 r + 1) integers strictly between k_i and k_{i+1}.
    assert Q(n, 9) - 2 * r - 1 > 12 * m * (2 * r + 1)
    return True


def check_certificate():
    p = 2**127 - 1  # prime (Lucas)
    assert lucas_lehmer(127)
    for m in 2, 3, 5:
        assert certificate(m, p)
    return "p = 2^127 - 1, m = 2, 3, 5"


def theta_flats(strands):
    """Flats by rank of the cycle matroid of two vertices joined by paths of these lengths."""
    # Ends in different blocks: every path misses an edge, and the rank is the number of edges.
    apart = [1]
    for l in strands:
        apart = mul(apart, [comb(l, j) for j in range(l)])
    # Ends in one block: every path is complete or misses at least two edges, and at least one is
    # complete. The rank is the number of edges minus (complete paths - 1).
    some, none = [1], [1]
    for l in strands:
        partial = [comb(l, j) for j in range(l - 1)] or [0]
        none = mul(none, partial)
        some = mul(some, partial + [0] * (l - 1 - len(partial)) + [1] if l > 1 else [1])
    none += [0] * (len(some) - len(none))
    joined = [0] + [x - y for x, y in zip(some, none)]
    size = max(len(apart), len(joined))
    pad = [c + [0] * (size - len(c)) for c in (apart, joined)]
    return trim([x + y for x, y in zip(*pad)])


def check_binary():
    for strands in (1, 2, 2), (2, 2, 3), (1, 2, 3, 3), (1, 3, 3, 3):
        edges, size = [], 2
        for l in strands:
            path = [0] + list(range(size, size + l - 1)) + [1]
            size += l - 1
            edges += zip(path, path[1:])
        assert theta_flats(strands) == trim(connected_partitions(size, edges))
    # Example 3.2 of arXiv:2608.07342
    assert theta_flats((1, 27, 28, 28))[77:81] == [1648585224, 75732840, 1264437, 22275]
    W, elements = theta_flats((1, 29, 29, 29)), 88
    for _ in range(6):  # W_i(lift) = 2^i W_i + W_{i-1}, Lemma 3.1 of the same paper with q = 2
        W = [1] + [2**i * (W[i] if i < len(W) else 0) + W[i - 1] for i in range(1, len(W) + 1)]
        elements = 2 * elements + 1
    assert elements == W[1] == 5695 and W[83] < min(W[82], W[84])
    return "5695 elements, W_83 < min(W_82, W_84)"


def lucas_lehmer(e):
    M, x = 2**e - 1, 4
    for _ in range(e - 2):
        x = (x * x - 2) % M
    return x == 0


if __name__ == "__main__":
    for title, check in [
        ("flats = connected partitions", check_flats),
        ("Lemma 1", check_lemma1),
        ("Lemma 2", check_lemma2),
        ("building blocks and edge count", check_blocks),
        ("Lemma 3, exact totals", check_lemma3),
        ("Lemma 4", check_lemma4),
        ("joins of cliques", check_joins),
        ("explicit parameters for Theorem 1", check_certificate),
        ("a binary matroid from repeated lifts", check_binary),
    ]:
        print(f"ok  {title}: {check()}", flush=True)
