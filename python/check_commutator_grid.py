"""Exact group laws in Note 87, sections 3 and 4.

Reduced words keep the noncommutative order. For the two disjoint strips we
also use a direct product of free groups acted on by translation of indices.
"""
from itertools import product


def inv(w):
    return tuple(-x for x in w[::-1])


def mul(*words):
    w = []
    for v in words:
        for x in v:
            if w and w[-1] == -x:
                w.pop()
            else:
                w.append(x)
    return tuple(w)


def adj(x, y):
    return mul(x, y, inv(x))


def comm(x, y):
    return mul(adj(x, y), inv(y))


def grid(x, y, n, m):
    tiles = [adj(mul(x*i, y*j), comm(x, y))
             for i in reversed(range(n)) for j in range(m)]
    assert len(tiles) == n*m
    assert mul(*tiles) == comm(x*n, y*m)


def move(w, a, c):
    # Positive letters 1..99 at each site of Z^2. Check finite ranges.
    out = []
    for x in w:
        site, base = divmod(abs(x), 100)
        i, j = divmod(site, 100)
        i, j = i+a, j+c
        assert 0 < i < 100 and 0 < j < 100
        out.append((1 if x > 0 else -1)*((100*i+j)*100+base))
    return tuple(out)


def times(g, h):
    a, c, l, r = g
    b, d, u, v = h
    return a+b, c+d, mul(l, move(u, a, c)), mul(r, move(v, a, c))


def inverse(g):
    a, c, l, r = g
    return -a, -c, move(inv(l), -a, -c), move(inv(r), -a, -c)


def separate(a, c):
    x = (505001, 505002, -505001)
    y = (505003, -505004)
    g, h = (a, 0, x, ()), (0, c, (), y)
    z = times(times(g, h), times(inverse(g), inverse(h)))
    assert z == (0, 0, mul(x, move(inv(x), 0, c)), mul(move(y, a, 0), inv(y)))


if __name__ == "__main__":
    pairs = [((1,), (2,)), ((1, 2), (3, -1)), ((-1, 2, 1), (4, -2))]
    for (x, y), n, m in product(pairs, range(1, 22), range(1, 21)):
        grid(x, y, n, m)
    for a, c in product(range(-12, 13), repeat=2):
        separate(a, c)
    print("1260 ordered word grids and 625 separated commutators verified")
