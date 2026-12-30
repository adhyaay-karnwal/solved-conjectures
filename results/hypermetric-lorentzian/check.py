#!/usr/bin/env python3
"""Exact checks for the bound R <= 2^s for Lorentzian matrices of hypermetric type.

Everything is integer or rational arithmetic; nothing here replaces the proof.
Python 3.10 or newer, standard library only.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import comb, prod
import random

rng = random.Random(20261229)


# ---- Gaussian rationals as pairs (re, im) ----------------------------------------------------
def mul(a, b): return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
def add(a, b): return (a[0] + b[0], a[1] + b[1])
def conj(a): return (a[0], -a[1])


def det(m):
    """Determinant of a square matrix of Gaussian rationals, by elimination."""
    m = [[(Q(x), Q(y)) for x, y in r] for r in m]
    n, out = len(m), (Q(1), Q(0))
    for c in range(n):
        p = next((r for r in range(c, n) if m[r][c] != (0, 0)), None)
        if p is None:
            return (Q(0), Q(0))
        if p != c:
            m[c], m[p] = m[p], m[c]
            out = (-out[0], -out[1])
        out = mul(out, m[c][c])
        nrm = m[c][c][0] ** 2 + m[c][c][1] ** 2
        inv = (m[c][c][0] / nrm, -m[c][c][1] / nrm)
        for r in range(c + 1, n):
            if m[r][c] != (0, 0):
                f = mul(m[r][c], inv)
                f = (-f[0], -f[1])
                m[r] = [add(x, mul(f, y)) for x, y in zip(m[r], m[c])]
    return out


def real(z):
    assert z[1] == 0
    return z[0]


# ---- 2x2 Hermitian matrices as (a, d, x, y) = [[a, x+iy], [x-iy, d]] --------------------------
def hdet(m): return m[0] * m[1] - m[2] ** 2 - m[3] ** 2
def pair(m, n): return m[0] * n[1] + m[1] * n[0] - 2 * (m[2] * n[2] + m[3] * n[3])
def entries(m): return [[(m[0], 0), (m[2], m[3])], [(m[2], -m[3]), (m[1], 0)]]
def combo(m, t, n): return tuple(a + t * b for a, b in zip(m, n))
def rank_one(p):      # psi psi^* for psi in Z[i]^2
    o = mul(p[0], conj(p[1]))
    return (p[0][0] ** 2 + p[0][1] ** 2, p[1][0] ** 2 + p[1][1] ** 2, o[0], o[1])
def adj(m): return (m[1], m[0], -m[2], -m[3])


def gauss(b): return (rng.randint(-b, b), rng.randint(-b, b))


def positive(b=6):
    """A random positive definite matrix, often close to the boundary of the cone."""
    while True:
        m = combo(rank_one((gauss(b), gauss(b))), rng.choice([1, 1, 7]),
                  rank_one((gauss(2), gauss(2))))
        if hdet(m) > 0:
            return m


def form(ms):
    """The matrix H with v(psi)^* H v(psi) = prod_j psi^* M_j psi."""
    h = [[(1, 0)]]
    for m in ms:
        e, n = entries(m), len(h)
        new = [[(0, 0)] * (n + 1) for _ in range(n + 1)]
        for a in range(n):
            for b in range(n):
                for i in (0, 1):
                    for k in (0, 1):
                        new[a + i][b + k] = add(new[a + i][b + k], mul(h[a][b], e[i][k]))
        h = new
    return h


def D(ms): return real(det(form(ms))) if ms else Q(1)
def pairs(ms): return prod(pair(m, n) for m, n in combinations(ms, 2))


# ---- checks ----------------------------------------------------------------------------------
def check_theorem3():
    for s in range(1, 8):
        worst = None
        for _ in range(120 if s < 5 else 40):
            ms = [positive() for _ in range(s)]
            r = Q(D(ms), prod(map(hdet, ms)) * pairs(ms))
            assert r >= 1, (s, ms)
            assert s > 2 or r == 1          # equality for s = 1, 2
            worst = r if worst is None else min(worst, r)
        print(f"  Theorem 3, s={s}: least ratio {float(worst):.6f}")
    # control: the inequality is false with 1.05 on the right-hand side
    assert any(D(ms) < Q(21, 20) * prod(map(hdet, ms)) * pairs(ms)
               for ms in ([positive() for _ in range(3)] for _ in range(300)))


def check_identity_s3():
    """Proposition 5: for s=3 the determinant is given exactly, for all Hermitian matrices."""
    for _ in range(300):
        ms = [tuple(rng.randint(-9, 9) for _ in range(4)) for _ in range(3)]
        d = prod(map(hdet, ms))
        assert D(ms) == d * (pairs(ms) + d)
    print("  Proposition 5: identity for s=3, 300 samples")


def check_null_identity():
    """Steps 1 and 2: p vanishes on null M, and g there is given by (2)."""
    for s in range(2, 6):
        for _ in range(12):
            rest = [positive() for _ in range(s - 1)]
            psi = (gauss(4), gauss(4))
            n = rank_one(psi)
            if n[0] + n[1] == 0:
                continue
            assert D([n] + rest) == 0
            # g(n + t I) is a polynomial of degree s - 1 in t; interpolate it to t = 0
            ts = range(1, s + 1)
            val = {t: D([combo(n, t, (1, 1, 0, 0))] + rest) / hdet(combo(n, t, (1, 1, 0, 0)))
                   for t in ts}
            g0 = sum(val[t] * prod(Q(-u, t - u) for u in ts if u != t) for t in ts)
            assert g0 == D(rest) * prod(pair(n, m) for m in rest)
    print("  Steps 1 and 2: exact for s=2..5")


def ratio_u(P, s):
    """R_{u_s}(P); positive indices 0..s, negative indices s+1..2s."""
    neg = range(s + 1, 2 * s + 1)
    return Q(prod(P[i][k] for i, k in combinations(range(s + 1), 2))
             * prod(P[j][l] for j in neg for l in neg if j <= l),
             prod(P[i][j] for i in range(s + 1) for j in neg))


def check_theorem2():
    """Spinor formula (1), Hadamard step and the bound, for points of R^{1,3}."""
    for s in range(1, 8):
        best = Q(0)
        for _ in range(150):
            psi = [(gauss(6), gauss(6)) for _ in range(s + 1)]
            x = [rank_one(p) for p in psi]
            if any(pair(a, b) == 0 for a, b in combinations(x, 2)):
                continue
            V = [positive() for _ in range(s)]
            if s > 1 and rng.random() < .5:     # near the extremal configurations
                V = [combo(tuple(50 * c for c in x[j]), 1, positive()) for j in range(s)]
            vec = x + V
            P = [[Q(pair(a, b), 2) for b in vec] for a in vec]
            r = ratio_u(P, s)
            M = [adj(v) for v in V]
            num = prod(pair(a, b) for a, b in combinations(x, 2))
            den = prod(pair(a, v) for a in x for v in V)
            assert r == 2 ** s * Q(num * prod(map(hdet, M)) * pairs(M), den)
            assert num * D(M) <= den
            assert r <= 2 ** s
            best = max(best, r)
        print(f"  Theorem 2, s={s}: largest ratio found {float(best):.4f} <= {2 ** s}")


def lorentz(a, b): return a[0] * b[0] - sum(x * y for x, y in zip(a[1:], b[1:]))


def check_theorem1():
    """u_3 for matrices of rank up to 7 with positive diagonal: no normal form is used."""
    best = Q(0)
    for _ in range(3000):
        vec = []
        for _ in range(7):
            y = [rng.randint(-9, 9) for _ in range(rng.choice([2, 4, 6]))]
            y += [0] * (6 - len(y))
            n2 = sum(c * c for c in y)
            t = next(k for k in range(40) if k * k > n2)
            vec.append([t] + y)
        P = [[lorentz(a, b) for b in vec] for a in vec]
        r = ratio_u(P, 3)
        assert min(map(min, P)) > 0 and r <= 8
        best = max(best, r)
    print(f"  Theorem 1: 3000 matrices of order 7, largest ratio {float(best):.4f} <= 8")


def half_space(points, qs, bs):
    """Gram matrix of Section 5: null vectors at `points`, V at (b, q)."""
    d2 = lambda a, b: sum((x - y) ** 2 for x, y in zip(a, b))
    rows = [(a, Q(0)) for a in points] + list(zip(bs, qs))
    return [[(d2(a, b) + p + q) / 2 for b, q in rows] for a, p in rows]


def check_lower_bound():
    for s in (1, 2, 3, 4):
        a = [(Q(j), Q(j * j % 3)) for j in range(1, s + 1)]
        P = half_space([(Q(10 ** 9), Q(0))] + a, [Q(1, 10 ** 9)] * s, a)
        # entries p_ii of positive indices are 0 here and do not occur in the ratio
        r = ratio_u(P, s)
        assert Q(2 ** s) * (1 - Q(1, 10 ** 6)) < r <= 2 ** s
    print("  Lower bound: ratio within 10^-6 of 2^s for s=1..4")


def check_projection():
    """Lemma 4, with W the first 3 coordinates of R^{1,5}."""
    for _ in range(400):
        s = rng.randint(2, 6)
        V = []
        while len(V) < s:
            y = [rng.randint(-6, 6) for _ in range(5)]
            t = rng.randint(1, 16)
            if t * t > sum(c * c for c in y):
                V.append([t] + y)
        U = [v[:3] + [0, 0, 0] for v in V]
        idx = [(j, l) for j in range(s) for l in range(j, s)]
        assert (prod(lorentz(V[j], V[l]) for j, l in idx)
                <= prod(lorentz(U[j], U[l]) for j, l in idx))
    print("  Lemma 4: 400 random configurations")


def check_weights():
    """Reduction to unit weights: exponents of the repeated matrix and d(h) >= s."""
    def vectors(n, b):
        if n == 0:
            yield ()
            return
        for v in vectors(n - 1, b):
            for c in range(-b, b + 1):
                yield v + (c,)
    count = 0
    for h in vectors(4, 4):
        if sum(h) != 1:
            continue
        s = sum(-c for c in h if c < 0)
        assert sum(map(abs, h)) == 2 * s + 1
        assert (sum(c * c for c in h) - 1) // 2 == s + sum(comb(abs(c), 2) for c in h) >= s
        for c in h:
            copies = comb(abs(c), 2) + (-c if c < 0 else 0)
            assert copies == c * (c - 1) // 2
        count += 1
    print(f"  Reduction to unit weights: {count} vectors")


def question_det(a, b, q):
    s = len(a)
    dot = lambda u, v: sum(x * y for x, y in zip(u, v))
    dif = lambda u, v: [x - y for x, y in zip(u, v)]
    K = [[(prod(dot(dif(a[i], b[j]), dif(a[k], b[j])) + q[j] for j in range(s)), 0)
          for k in range(s)] for i in range(s)]
    rhs = (prod(q) * prod(dot(dif(b[j], b[l]), dif(b[j], b[l])) + q[j] + q[l]
                          for j, l in combinations(range(s), 2))
           * prod(dot(dif(a[i], a[k]), dif(a[i], a[k])) for i, k in combinations(range(s), 2)))
    return real(det(K)), rhs


def check_question():
    """Samples for the open Question of Section 6. Evidence only."""
    for s, d in ((2, 3), (3, 3), (4, 3), (5, 4)):
        for _ in range(150):
            pt = lambda: [rng.randint(-5, 5) for _ in range(d)]
            a, b = [pt() for _ in range(s)], [pt() for _ in range(s)]
            if rng.random() < .5:
                b = [list(x) for x in a]
            l, r = question_det(a, b, [Q(rng.randint(1, 12), rng.choice([1, 5, 40])) for _ in a])
            assert l >= r
    print("  Open question: 600 samples, no violation (not a proof)")


if __name__ == "__main__":
    check_weights()
    check_projection()
    check_theorem3()
    check_identity_s3()
    check_null_identity()
    check_theorem2()
    check_theorem1()
    check_lower_bound()
    check_question()
    print("all checks passed")
