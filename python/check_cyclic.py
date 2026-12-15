"""Exact checks of notes 2-4. No differential topology is inferred from a run.

The first part works in a free additive module on abstract lift symbols x_i.
It gives an integral certificate for the finite difference extraction, so no
test for numerical torsion-freeness is needed. The second checks winding and
framing of motions using finite permutations and exact rational numbers.
"""
from fractions import Fraction
from itertools import product
from math import gcd


def vec(*entries):
    out = {}
    for basis, coefficient in entries:
        out[basis] = out.get(basis, 0) + coefficient
    return {basis: coefficient for basis, coefficient in out.items() if coefficient}


def difference(n, m):
    # rel(n,m) = m x_n - n x_m.
    rel_hi = [(n, m + 1), (m + 1, -n)]
    rel_lo_negated = [(n, -m), (m, n)]
    return vec(*rel_hi, *rel_lo_negated)


def check_integral():
    for n, m in product(range(1, 68), repeat=2):
        assert difference(n, m) == vec((n, 1), (m + 1, -n), (m, n))
        # Extract the constant term in a free module on s and d.
        assert vec(("s", n + 1), ("d", n * (n + 1)),
                   ("s", -n), ("d", -n * (n + 1))) == {"s": 1}
        q = lambda a: a * (a - 1)
        assert q(n+2) - 2*q(n+1) + q(n) == 2
        assert gcd(gcd(q(n), q(n+1)), q(n+2)) == 2


def sign_exponent(permutation):
    n = len(permutation)
    assert sorted(permutation) == list(range(n))
    seen = set()
    cycles = 0
    for i in range(n):
        if i not in seen:
            cycles += 1
            while i not in seen:
                seen.add(i)
                i = permutation[i]
    return n - cycles


def check_motion():
    for n in range(1, 97):
        centers = [Fraction(1 + 3*i, 3*n) for i in range(n)]
        for turns in (-37, -2, -1, 0, 1, 2, 3, 23, 98):
            destination = [(i + turns) % n for i in range(n)]
            wind = [(i + turns) // n for i in range(n)]
            assert sum(wind) == turns
            for i in range(n):
                assert centers[destination[i]] - centers[i] + wind[i] == Fraction(turns, n)
            length = sign_exponent(destination)
            assert length == n - gcd(n, turns)
            assert (length - turns*(n - 1)) % 2 == 0
            if turns == 1:
                assert wind == [0]*(n-1) + [1]
                assert length == n-1
        # Motion P lifts to P+(n-1)epsilon, s=P-epsilon is fixed.
        assert vec(("P", 1), ("e", n - 1), ("e", -n)) == {"P": 1, "e": -1}


def check_cabling():
    # In the model Z{P} + (Z/2){e,t}, E_(m,i)(P) = m P + i t.
    def insert(m, i, h):
        p, e, t = h
        return m*p, e, (t + i*p) % 2

    def lift(n, h):
        p, e, t = h
        return p, (n*e+(n-1)*p) % 2, n*t % 2

    for m, n, i, k, e, t in product(range(-5, 6), range(1, 18), (0, 1),
                                   (0, 1), (0, 1), (0, 1)):
        h = (1, e, t)
        assert insert(m, i, insert(n, k, h)) == insert(m*n, (i*n+k) % 2, h)
        # g components, each with longitudinal degree m/g in the cover.
        # Normal-frame loop of the cable is traversed n/g times.
        g = gcd(m, n)
        a, b, c = insert(m//g, (n//g)*i, lift(n//g, h))
        assert lift(n, insert(m, i, h)) == (g*a, (g*b) % 2, (g*c) % 2)
        assert lift(n, (1, 1, 0)) == (1, 1, 0)


def main():
    check_integral()
    check_motion()
    check_cabling()
    print("PASS integral certificates, cyclic motions through 96 sheets, framed cabling identities")


if __name__ == "__main__":
    main()
