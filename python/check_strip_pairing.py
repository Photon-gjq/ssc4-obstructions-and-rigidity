"""Check Note 89 over finite fields and in the integral free group."""
from itertools import product
from random import Random
from check_commutator_grid import adj, comm, inv, mul


def rank(rows, r):
    a = [row[:] for row in rows]
    k = 0
    for j in range(len(a[0])):
        i = next((i for i in range(k, len(a)) if a[i][j] % r), None)
        if i is None:
            continue
        a[i], a[k] = a[k], a[i]
        w = pow(a[k][j], -1, r)
        for i in range(k + 1, len(a)):
            v = a[i][j]*w
            a[i] = [(x - v*y) % r for x, y in zip(a[i], a[k])]
        k += 1
    return k


def test(r, b):
    assert sum(b) % r == 1
    c = [[b[(j-i) % r] for j in range(r)] for i in range(r)]
    a = [[(row[j] - row[j-1]) % r for j in range(r)] for row in c]
    assert rank(c, r) == r and rank(a, r) == r-1
    assert sum(a[0][j]*(r-j) for j in range(1, r)) % r == 1
    assert all(sum(row) % r == 0 for row in a)


def words():
    for F, X, S in product(((1,), (1, 2, -1), (1, -2), (3, 4)), repeat=3):
        d = comm(S, F)
        k = adj(F, X)
        assert comm(S, k) == mul(adj(d, adj(F, comm(S, X))), comm(d, k))
        assert comm(S, mul(F, X)) == mul(d, adj(F, comm(S, X)))


if __name__ == "__main__":
    words()
    rng = Random(89)
    n = 0
    for r in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29):
        if r <= 5:
            sample = product(range(r), repeat=r-1)
        else:
            sample = [tuple(rng.randrange(r) for _ in range(r-1)) for _ in range(100)]
        for v in sample:
            test(r, v + ((1 - sum(v)) % r,))
            n += 1
    print(n, "norm-one lists and 64 pairs of free group identities verified")
