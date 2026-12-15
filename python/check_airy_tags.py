"""Finite combinatorics and grading checks for Note 57. No gauge-theory code."""
from itertools import product
from math import comb

target = (-1, -1, -1, 0)


def framed(q):
    a, b, c, d = q
    return -4 * (a+b+c) - 24*d


def check(qs):
    assert sum(map(framed, qs)) == 12
    assert all(framed(q) % 4 == 0 for q in qs)
    neg = [i for i, q in enumerate(qs) if min(q) < 0]
    if len(neg) == 1:
        i = neg[0]
        others = [sum(q[r] for j, q in enumerate(qs) if j != i) for r in range(4)]
        assert min(others) >= 0
        assert tuple(target[r]-others[r] for r in range(4)) == qs[i]
        return 0
    d = next(i for i, q in enumerate(qs) if sum(q) < 0)
    if not any(j != d and min(q[:3]) < 0 for j, q in enumerate(qs)):
        d = next(j for j in neg if j != d)
        assert qs[d][3] < 0
    assert sum(qs[d]) < 0 or qs[d][3] < 0
    j = next(j for j, q in enumerate(qs) if j != d and min(q[:3]) < 0)
    chosen = []
    for r in range(3):
        chosen.append(j if qs[j][r] < 0 else
                      next(i for i, q in enumerate(qs) if q[r] < 0))
    assert all(qs[i][r] < 0 for r, i in enumerate(chosen))
    s = chosen.count(j)
    assert 1 <= s <= 3 and (3*s - framed(qs[j])) % 4 != 0
    return s


def check_anchors():
    counts = [0]*4
    # Enumerate decompositions by choosing each coordinate independently.
    for length, radius in [(2, 4), (3, 2), (4, 1)]:
        choices = []
        for total in target:
            parts = []
            for first in product(range(-radius, radius+1), repeat=length-1):
                last = total - sum(first)
                if abs(last) <= radius:
                    parts.append((*first, last))
            choices.append(parts)
        for cols in product(*choices):
            counts[check(tuple(zip(*cols)))] += 1
    assert min(counts) > 0
    return counts


def check_differences():
    for d in range(-8, 9):
        for m, n in product(range(6), repeat=2):
            degree = lambda i, j: d*(i-j)
            assert degree(m+1, n+1) == degree(m, n)
            for order in range(1, 8):
                diff = sum((-1)**(order-i) * comb(order, i) * degree(m+i, n)
                           for i in range(order+1))
                assert diff == (d if order == 1 else 0)
    for r in [1, 2, 3]:
        for j in range(-120, 120, 4):
            for unused in range(-120, 120, 4):
                assert (-3*r-(j-unused)) % 4 != 0


if __name__ == "__main__":
    result = check_anchors()
    check_differences()
    print("PASS: decompositions by selected projection count 0,1,2,3:", result)
