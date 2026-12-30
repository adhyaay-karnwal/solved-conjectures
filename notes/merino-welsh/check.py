"""Exact checks for WEIGHTED.md, standard library only (about a second).

1. The two windows for theta, by integer comparisons.
2. The factor 62 and the evaluations used in the proof, by brute force on small graphs.
"""
from fractions import Fraction as F
from itertools import product


def power_less(a, m, b, n):
    """a**m < b**n for positive rationals."""
    a, b = F(a), F(b)
    return a.numerator ** m * b.denominator ** n < b.numerator ** n * a.denominator ** m


# theta <= log(93/32)/log(31/4) < 5211/10000   <=>  (93/32)^10000 < (31/4)^5211
assert power_less(F(93, 32), 10000, F(31, 4), 5211)
# theta >= log(x)/log(y) > 4838/10000, x = 16 (3125/576)^2 / 62, y = 4096/62  <=>  y^4838 < x^10000
x, y = 16 * F(3125, 576) ** 2 / 62, F(4096, 62)
assert power_less(y, 4838, x, 10000)
# constants c_d = (d-1)^(d-1) / (d(d-2))^(d/2-1): c_3 squared, and c_6
assert F(2 ** 4, 3) == F(16, 3) and F(5 ** 5, 24 ** 2) == F(3125, 576)
# remark: with A(S(H))^(1/n) -> 9*5*(25/21)^2 = 3125/49 the lower bound becomes 0.4846
assert 45 * F(25, 21) ** 2 == F(3125, 49)
assert power_less(F(3125, 49) ** 2 / 62, 4846, x, 10000)
# six edges at a vertex: all orientations except source and sink
assert sum(0 < sum(s) < 6 for s in product((0, 1), repeat=6)) == 62


def counts(n, edges):
    acyclic = strong = 0
    for bits in product((0, 1), repeat=len(edges)):
        reach = [[i == j for j in range(n)] for i in range(n)]
        arcs = [(u, v) if b else (v, u) for (u, v), b in zip(edges, bits)]
        for u, v in arcs:
            reach[u][v] = True
        for k in range(n):
            for i in range(n):
                if reach[i][k]:
                    for j in range(n):
                        reach[i][j] = reach[i][j] or reach[k][j]
        acyclic += not any(reach[v][u] for u, v in arcs)
        strong += all(reach[v][u] for u, v in arcs)
    return acyclic, strong


def trees(n, edges):
    m = [[F(0)] * n for _ in range(n)]
    for u, v in edges:
        m[u][u] += 1; m[v][v] += 1; m[u][v] -= 1; m[v][u] -= 1
    d = F(1)
    for i in range(n - 1):
        d *= m[i][i]
        for j in range(i + 1, n - 1):
            f = m[j][i] / m[i][i]
            for k in range(i, n - 1):
                m[j][k] -= f * m[i][k]
    return d


def doubled(n, e): return n, e * 2
def subdivided(n, e): return n + len(e), [x for i, (u, v) in enumerate(e) for x in ((u, n + i), (n + i, v))]


def tutte(n, edges, x, y):
    """Subset expansion for a connected graph."""
    total = F(0)
    for bits in product((0, 1), repeat=len(edges)):
        comp = list(range(n))
        for (u, v), b in zip(edges, bits):
            if b:
                comp = [comp[u] if c == comp[v] else c for c in comp]
        k = len(set(comp))
        total += F(x - 1) ** (k - 1) * F(y - 1) ** (k + sum(bits) - n)
    return total


K4 = (4, [(a, b) for a in range(4) for b in range(a)])
theta = (2, [(0, 1)] * 3)
for n, e in (K4, theta):
    a, c = counts(n, e); t = trees(n, e); m = len(e)
    a2, c2 = counts(*doubled(n, e)); assert a2 == a and trees(*doubled(n, e)) == 2 ** (n - 1) * t
    a3, c3 = counts(*subdivided(n, e)); assert c3 == c and trees(*subdivided(n, e)) == 2 ** (m - n + 1) * t
    assert a3 == 3 ** (m - n + 1) * tutte(n, e, 4, F(2, 3))
# bipartite cubic graph on two vertices: strong orientations of the double are at most 62^(n/2)
assert counts(*doubled(*theta))[1] <= 62
# multiplicativity over one-vertex unions, on a triangle glued to a digon
tri, dig = (3, [(0, 1), (1, 2), (2, 0)]), (2, [(0, 1)] * 2)
glued = (4, tri[1] + [(2, 3)] * 2)
assert counts(*glued) == tuple(p * q for p, q in zip(counts(*tri), counts(*dig))) and trees(*glued) == trees(*tri) * trees(*dig)
# the 6-cycle is a 2-lift of the triangle and rho(C_6) > rho(C_3)^2
rho = [F(a * c) / trees(k, e) ** 2 for k in (3, 6) for e in [[(i, (i + 1) % k) for i in range(k)]] for a, c in [counts(k, e)]]
assert rho == [F(4, 3), F(31, 9)] and rho[1] > rho[0] ** 2
print("all checks passed")
