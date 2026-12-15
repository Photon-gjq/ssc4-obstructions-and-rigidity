"""Exact lattice tests of Note 94, including genuine diagonal skew terms.

This models allowed target values, with no existence claims about U.
"""
from itertools import combinations_with_replacement, product
from random import Random
from math import prod

rng = Random(94)
basis = tuple(tuple(int(i == j) for i in range(4)) for j in range(4))
triples = list(product(range(4), repeat=3))


def plus(u, v, n=1):
    return tuple(x+n*y for x, y in zip(u, v))


def sample(d):
    table = {}
    for i, j, k in combinations_with_replacement(range(4), 3):
        if i == j or j == k:
            table[i, j, k] = 0 if d % 2 else rng.choice([0, d//2])
        else:
            table[i, j, k] = rng.randrange(d)
    return {a: (-1)**sum(i > j for i, j in ((a[0], a[1]), (a[1], a[2]), (a[0], a[2])))
            * table[tuple(sorted(a))] % d for a in triples}


def evaluate(t, u, v, w, d):
    return sum(a*u[i]*v[j]*w[k] for (i, j, k), a in t.items()) % d


def basis_sample():
    b = list(basis)
    for _ in range(9):
        i, j = rng.sample(range(4), 2)
        b[i] = plus(b[i], b[j], rng.choice([-2, -1, 1, 2]))
    return b


def rows(t, b, d):
    return tuple((-1)**(3-i)*evaluate(t, *(b[j] for j in range(4) if j != i), d) % d
                 for i in range(4))


def check(t, b, d):
    x, y, z, c = b
    old = rows(t, b, d)
    new = rows(t, [plus(x, c), y, z, c], d)
    assert new[0] == old[0] and new[3] == (old[3]-old[0]) % d
    e = rows(t, [plus(x, y), y, z, c], d)
    diag = evaluate(t, y, y, z, d)
    assert (e[3]-old[3]) % d == diag and (2*diag) % d == 0
    n = [rng.randrange(1, 11) for _ in b]
    scaled = [tuple(m*a for a in v) for m, v in zip(n, b)]
    for indices in triples:
        q = prod(n[i] for i in indices)
        assert evaluate(t, *(scaled[i] for i in indices), d) == (
            q*evaluate(t, *(b[i] for i in indices), d)) % d
    m = n[1]
    v = tuple(m*a for a in y)
    w = tuple(m*a for a in z)
    assert (evaluate(t, v, v, plus(v, w), d)-evaluate(t, v, v, w, d)) % d == (
        m**3 * evaluate(t, y, y, y, d)) % d
    return diag != 0


if __name__ == "__main__":
    nonzero = 0
    for d in range(2, 26):
        for _ in range(20):
            nonzero += check(sample(d), basis_sample(), d)
    assert nonzero
    print("480 skew tables, 30720 degree checks,", nonzero, "nonzero shear corrections")
