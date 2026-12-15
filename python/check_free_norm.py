"""Exact small-characteristic tests for Note 95.

Enumerate GL(3,2) on symmetric trilinear forms. At every even multiple
of the matrix order an alternating tensor norm must vanish.
"""
from itertools import product, combinations_with_replacement
from math import gcd


def act(m, v):
    return ((m[0] if v & 1 else 0) ^
            (m[1] if v & 2 else 0) ^
            (m[2] if v & 4 else 0))


def mul(m, k):
    return tuple(act(m, v) for v in k)


unit = (1, 2, 4)
triples = list(combinations_with_replacement(unit, 3))
idx = {e: i for i, e in enumerate(triples)}
alt = 1 << idx[unit]


def induced(m):
    rows = []
    for x in triples:
        choices = [[i for i in unit if act(m, v) & i] for v in x]
        row = 0
        for a in product(*choices):
            row ^= 1 << idx[tuple(sorted(a))]
        rows.append(row)
    return rows


def normrows(m, n):
    rows = [0]*10
    k = unit
    for _ in range(n):
        rows = [a ^ b for a, b in zip(rows, induced(k))]
        k = mul(m, k)
    assert k == unit
    return rows


def check():
    orders = {}
    total = 0
    for m in product(range(1, 8), repeat=3):
        if len({act(m, v) for v in range(8)}) != 8:
            continue
        k = m
        order = 1
        while k != unit:
            k = mul(m, k)
            order += 1
            assert order <= 7
        orders[order] = orders.get(order, 0) + 1
        # Any even multiple of the order either has this norm, or zero.
        rows = normrows(m, order if order % 2 == 0 else 2*order)
        for tab in range(1024):
            value = sum(((bin(tab & r).count("1") & 1) << i)
                        for i, r in enumerate(rows))
            assert value != alt
            total += 1
    assert sum(orders.values()) == 168
    assert total == 172032
    j4 = normrows((1, 3, 6), 4)
    assert j4[idx[unit]] == j4[idx[(2, 2, 4)]] == (1 << idx[(1, 1, 1)])
    return orders, total


def swap():
    # M=(12) times sign on coordinate 3, v=e1+e2, n=4.
    # Multiplying by four, a fixed point of the square requires
    # translation (2,2,0,0)=0 mod 4, impossible. Thus the action is free.
    v = (1, 1, 0, 0)
    assert any((2*x) % 4 for x in v)
    # Check invariant covectors (a,a,0,b) and the norm lattice.
    vals = {a*v[0]+a*v[1]+b*v[3] for a, b in product(range(-5, 6), repeat=2)}
    assert gcd(4, *vals) == 2
    def M(w):
        return w[1], w[0], -w[2], w[3]
    def N(w):
        return tuple(2*(x+y) for x, y in zip(w, M(w)))
    assert N((1, 0, 0, 0)) == tuple(2*x for x in v)


if __name__ == "__main__":
    print("GL(3,2) by order and tested norms", check())
    swap()
    print("Order-four affine action and norm lattice verified")
