#!/usr/bin/env python3
"""Exact checks of the sum-of-squares certificates in PROOF.md.

Standard library only; all arithmetic is rational. The proof does not depend on this
script. It recomputes both sides of each formula by unrelated routes:

  1. Theorem 1, the subset-sum formula for the Bezoutian, for all 1 <= m <= n <= 9.
  2. Theorem 2, by comparing U^{-1} (Phi^T D Phi) U^{-T} with the Newton-sum Hermite
     matrix, for all 0 <= k < n <= 8. This includes (7,2), the first pair left open
     by arXiv:2605.25743.
  3. The coordinate-direction formula in Section 6.
  4. The explicit discriminant formula, against the Sylvester resultant.
"""
import random
from fractions import Fraction as Q
from itertools import combinations
from math import comb, factorial, prod

random.seed(20261229)


def roots(n):
    return [Q(random.randint(-9, 9), random.randint(1, 4)) for _ in range(n)]


def mul(p, q):
    r = [Q(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] += a * b
    return r


def subset_sum(xs, a):
    """Coefficients (constant term first) of sum over |A|=a of prod (T - x_i)."""
    e = [[Q(1)]] + [[Q(0)] * (j + 1) for j in range(1, a + 1)]
    for x in xs:
        for j in range(a, 0, -1):
            e[j] = [u + v for u, v in zip(e[j], mul(e[j - 1], [-x, Q(1)]))]
    return e[a]


def ev(p, t):
    r = Q(0)
    for c in reversed(p):
        r = r * t + c
    return r


def derivative(p):
    return [i * c for i, c in enumerate(p)][1:]


def det(M):
    M = [row[:] for row in M]
    d = Q(1)
    for i in range(len(M)):
        p = next((r for r in range(i, len(M)) if M[r][i]), None)
        if p is None:
            return Q(0)
        if p != i:
            M[i], M[p] = M[p], M[i]
            d = -d
        d *= M[i][i]
        for r in range(i + 1, len(M)):
            c = M[r][i] / M[i][i]
            if c:
                M[r] = [a - c * b for a, b in zip(M[r], M[i])]
    return d


def matmul(A, B):
    return [[sum(a * b for a, b in zip(r, c)) for c in zip(*B)] for r in A]


def rows(xs, k):
    """The pairs (weight, coefficients of F_J) for 1 <= |J| <= k+1."""
    n = len(xs)
    for j in range(1, k + 2):
        for J in combinations(range(n), j):
            rest = [x for i, x in enumerate(xs) if i not in J]
            yield Q(1, comb(k + 1, j)), subset_sum(rest, n - k - 1)


def discriminant(p):
    """(-1)^{m(m-1)/2} Res(p, p') / lc(p), from the Sylvester matrix."""
    m, q = len(p) - 1, derivative(p)
    if m == 1:
        return Q(1)
    N = 2 * m - 1
    S = [[Q(0)] * i + p[::-1] + [Q(0)] * (N - m - 1 - i) for i in range(m - 1)]
    S += [[Q(0)] * i + q[::-1] + [Q(0)] * (N - m - i) for i in range(m)]
    return (-1) ** (m * (m - 1) // 2) * det(S) / p[-1]


def check_identity(n, m):
    xs, k = roots(n), n - m
    s, t = Q(random.randint(-20, 20), 7), Q(random.randint(21, 40), 3)
    f, g = subset_sum(xs, m), subset_sum(xs, m - 1)
    left = (ev(f, s) * ev(g, t) - ev(g, s) * ev(f, t)) / (s - t)
    assert left == sum(w * ev(F, s) * ev(F, t) for w, F in rows(xs, k)), (n, m)


def kth_derivative(xs, k):
    p = [Q(1)]
    for x in xs:
        p = mul(p, [-x, Q(1)])
    for _ in range(k):
        p = derivative(p)
    return p


def check_hermite(n, k):
    xs, m = roots(n), n - k
    p = kth_derivative(xs, k)
    f = [c / p[-1] for c in p]
    # Newton sums s_0, ..., s_{2m-2} from the coefficients.
    e = [(-1) ** i * f[m - i] for i in range(m + 1)]
    s = [Q(m)]
    for r in range(1, 2 * m - 1):
        v = sum((-1) ** (i - 1) * e[i] * s[r - i] for i in range(1, min(r - 1, m) + 1))
        if r <= m:
            v += (-1) ** (r - 1) * r * e[r]
        s.append(v)
    H = [[s[i + j] for j in range(m)] for i in range(m)]
    U = [[f[i + j + 1] if i + j + 1 <= m else Q(0) for j in range(m)] for i in range(m)]
    c = Q(k + 1, comb(n, k) ** 2)
    R = list(rows(xs, k))
    B = [[c * sum(w * F[i] * F[j] for w, F in R) for j in range(m)] for i in range(m)]
    assert matmul(matmul(U, H), U) == B, (n, k)
    assert abs(det(U)) == 1
    lead = Q(factorial(n), factorial(m))
    assert discriminant(p) == lead ** (2 * m - 2) * det(B), (n, k)


def check_discriminant(n, k):
    """The fully expanded sum of squares over m-subsets of rows."""
    xs, m = roots(n), n - k
    R = list(rows(xs, k))
    total = sum(prod((w for w, _ in S), start=Q(1)) * det([F for _, F in S]) ** 2
                for S in combinations(R, m))
    c = Q(k + 1, comb(n, k) ** 2)
    lead = Q(factorial(n), factorial(m))
    assert discriminant(kth_derivative(xs, k)) == lead ** (2 * m - 2) * c ** m * total, (n, k)
    # Each square is unchanged when all roots move by the same amount.
    moved = list(rows([x + Q(5, 3) for x in xs], k))
    for _ in range(20):
        pick = random.sample(range(len(R)), m)
        assert det([R[i][1] for i in pick]) == det([moved[i][1] for i in pick])


def check_direction(n, m):
    """The formula of Section 6 for the derivative in one coordinate direction."""
    xs = roots(n)
    s, t = Q(random.randint(-20, 20), 7), Q(random.randint(21, 40), 3)
    f, rest = subset_sum(xs, m), xs[1:]
    a = subset_sum(rest, m - 1)
    left = (ev(f, s) * ev(a, t) - ev(a, s) * ev(f, t)) / (s - t)
    right = ev(a, s) * ev(a, t)
    if m < n:
        right += sum(w * ev(F, s) * ev(F, t) for w, F in rows(rest, n - 1 - m))
    assert left == right, (n, m)


def main():
    count = 0
    for n in range(1, 10):
        for m in range(1, n + 1):
            check_identity(n, m)
            count += 1
    print(f"Theorem 1: {count} pairs (n,m) with n <= 9")
    for n in range(1, 10):
        for m in range(1, n + 1):
            check_direction(n, m)
    print("Section 6: coordinate directions for the same pairs")
    count = 0
    for n in range(1, 9):
        for k in range(n):
            check_hermite(n, k)
            count += 1
    print(f"Theorem 2: {count} pairs (n,k) with n <= 8, including (7,2)")
    pairs = [(3, 1), (4, 1), (4, 2), (5, 2), (5, 3), (6, 4)]
    for n, k in pairs:
        check_discriminant(n, k)
    print(f"Theorem 3: expanded formula for (n,k) in {pairs}")


if __name__ == "__main__":
    main()
