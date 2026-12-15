"""Arithmetic tests for Note 26, with no topological assertions."""
from itertools import product
from math import gcd
from random import Random
from sympy import Matrix, eye

rng = Random(26)


def primitive(x):
    return x / gcd(*[int(a) for a in x])


def basis():
    b = eye(4)
    for _ in range(8):
        i, j = rng.sample(range(4), 2)
        b[:, i] += rng.choice([-2, -1, 1, 2])*b[:, j]
    return b


def check_shears(samples=40):
    j = Matrix([[0, 1], [-1, 0]])
    n = 0
    for _ in range(samples):
        b, q = basis(), basis()
        omega = q.T * Matrix.diag(rng.randrange(1, 8)*j, rng.randrange(2, 30)*j) * q
        cols = b.inv()
        v = b[:, 0]
        for i in (1, 2, 3):
            c = cols[i, :]
            w = primitive((c * omega.adjugate()).T)
            d = eye(4) + w * c
            assert d.det() == 1 and d.T * omega * d == omega and d * v == v
            assert (d-eye(4))*b[:, i] == w
            for m in range(2, 26):
                # Countercheck divisibility in the rank-one tensor.
                for r in range(m):
                    assert (all((int(a)*r) % m == 0 for a in w) == (r == 0))
            n += 1
    return n


def cover():
    return basis()*Matrix.diag(*(rng.randint(1, 6) for _ in range(4)))*basis()


def order(d, dv):
    return d//gcd(d, *[int(a) for a in dv])


def sign(d, dv):
    return (d-d//order(d, dv)) % 2


def check_towers(samples=36):
    count = 0
    for _ in range(samples):
        m, n = cover(), cover()
        a, b = int(m.det()), int(n.det())
        A, B = m.adjugate(), n.adjugate()
        assert B*A == (m*n).adjugate()
        par = [sign(a, A[:, i]) for i in range(4)]
        for _ in range(20):
            x = primitive(Matrix([rng.randint(-6, 6) for _ in range(3)]+[rng.randint(1, 9)]))
            y = A*x
            z = B*y
            t = order(a, y)
            lift = y*t/a
            assert all(v.is_Integer for v in lift) and gcd(*map(int, lift)) == 1
            assert t*order(b, B*lift) == order(a*b, z)
            e = sign(a, y)
            assert e == sum(int(c)*p for c, p in zip(x, par)) % 2
            assert sign(a*b, z) == (b*e+sign(b, B*y)) % 2
            count += 1
    return count


def check_separation():
    count = 0
    for cutoff in (1, 2, 5, 9, 20, 32):
        n = 6*(cutoff+1)
        for y in product(range(-6, 7), repeat=3):
            if any(y):
                for k in (n, n+1):
                    t = k//gcd(k, *y)
                    assert t > cutoff
                    count += 1
        assert gcd(n**3, (n+1)**3) == 1
        for m in range(2, 100):
            for u in range(1, m):
                assert (u*n**3) % m or (u*(n+1)**3) % m
    return count


if __name__ == "__main__":
    print(check_shears(), "primitive transvections with torsion tests")
    print(check_towers(), "tower checks, including exchange parity")
    print(check_separation(), "orders separating a selected line")
