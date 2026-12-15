"""Exact arithmetic behind Notes 47 and 48. No numerical complex phases.

A character value is its angle in Q/Z. Work in Smith coordinates for
L = diag(n_i) Z^4, using several generators of the same cyclic quotient.
"""
from fractions import Fraction as F
from itertools import product
from math import gcd, prod


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def phase(x, y):
    return dot(x, y) % 1


def test_based():
    x = (F(3, 11), F(-1, 8), F(5, 14), F(17, 13))
    for v in product(range(-1, 2), repeat=4):
        for xi in product(range(-1, 2), repeat=4):
            end = tuple(a + b for a, b in zip(x, v))
            # Use lifted phases for the winding before reducing modulo 1.
            assert dot(end, xi) - dot(x, xi) == dot(v, xi)
            # The multiplier change from x to s is the value of g_x(s).
            z = tuple(a / 3 for a in x)
            s = tuple(a + F(5, 7) * b for a, b in zip(x, v))
            assert (-dot(xi, z) + dot(xi, x) + dot(xi, s) - dot(xi, x)) % 1 == (
                -dot(xi, z) + dot(xi, s)) % 1


def angles(n, chi, k):
    return tuple((a + b) / m for m, a, b in zip(n, chi, k))


def test_cover(n):
    cosets = list(product(*(range(m) for m in n)))
    d = prod(n)
    reps = list(product((F(0), F(1, 2)), repeat=4))
    reps.append((F(1, 7), F(1, 3), F(2, 7), F(3, 8)))
    for chi in reps:
        sectors = set(angles(n, chi, k) for k in cosets)
        assert len(sectors) == d
        dual = tuple((-x) % 1 for x in chi)
        assert {tuple((-x) % 1 for x in psi) for psi in sectors} == {
            angles(n, dual, k) for k in cosets}
        for psi in sectors:
            assert tuple((m * b) % 1 for b, m in zip(psi, n)) == chi
        for i in range(4):
            shifted = tuple(a + int(j == i) for j, a in enumerate(chi))
            after = {tuple(x % 1 for x in angles(n, shifted, k)) for k in cosets}
            assert after == sectors
        # Each nontrivial difference character gives all roots of its
        # order with equal multiplicities, hence zero character sum.
        fixed = min(sectors)
        for psi in sectors:
            diff = tuple(a - b for a, b in zip(psi, fixed))
            vals = [phase(diff, c) for c in cosets]
            order = len(set(vals))
            assert (order == 1) == (psi == fixed)
            assert sorted(vals) == [F(j, order) for j in range(order)
                                    for _ in range(d // order)]
            for c in cosets:
                assert (phase(psi, c) - phase(fixed, c)) % 1 == phase(diff, c)


def test_cyclic(p):
    n = (p, 1, 1, 1)
    for i in range(-p, 2 * p):
        if gcd(i, p) != 1:
            continue
        v = (i, -3, 5, 2)
        w = tuple(p * a // m for a, m in zip(v, n))  # in an L-basis
        assert any(t % p for t in w)
        real_fixed = 0
        for chi in product((F(0), F(1, 2)), repeat=4):
            roots = {phase(angles(n, chi, (j, 0, 0, 0)), v) for j in range(p)}
            assert len(roots) == p
            assert all((p * z) % 1 == phase(chi, w) for z in roots)
            if p == 2:
                if phase(chi, w) == F(1, 2):
                    assert roots == {F(1, 4), F(3, 4)}
                    real_fixed += 1
                else:
                    assert roots == {F(0), F(1, 2)}
        if p == 2:
            assert real_fixed == 8


if __name__ == "__main__":
    test_based()
    for sizes in [(2, 1, 1, 1), (3, 1, 1, 1), (5, 1, 1, 1),
                  (2, 4, 1, 1), (2, 2, 2, 2), (2, 2, 6, 1)]:
        test_cover(sizes)
    for modulus in [2, 3, 4, 5, 7, 11]:
        test_cyclic(modulus)
    print("PASS: basepoint winding, sector monodromy, orthogonality, real lifts")
