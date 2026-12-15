"""Exact checks on the identities in Notes 52--55, not diffeomorphism tests."""
from collections import Counter
from itertools import combinations, product
from fractions import Fraction as Q


def combine(*words):
    """Free product of letters F,G with an additive abelian translation group."""
    out = []
    for word in words:
        for a in word:
            if isinstance(a, tuple):
                if out and isinstance(out[-1], tuple):
                    b = out.pop()
                    a = tuple(x+y for x, y in zip(a, b))
                if any(a):
                    out.append(a)
            elif out and out[-1] == a.swapcase():
                out.pop()
            else:
                out.append(a)
    return out


def inverse(word):
    return [tuple(-x for x in a) if isinstance(a, tuple) else a.swapcase()
            for a in reversed(word)]


def translation(x, y):
    return [(x, y)]


def test_composition():
    F, G = ["F"], ["G"]
    H = combine(F, G)
    for i in range(14):
        t = Q(i, 13)
        q = combine(F, translation(t, 0), G, translation(0, t),
                    inverse(combine(H, translation(t, t))))
        assert q == combine(F, translation(t, 0), G, translation(-t, 0),
                            inverse(H))
        if t == 0:
            assert q == []
        # In the two paths of Note 55 take the time to be 1-t.
        path1 = combine(F, translation(1, 0), translation(t-1, 0),
                        G, translation(0, 1), translation(0, t-1))
        path2 = combine(q, H, translation(1, 1), translation(t-1, t-1))
        assert path1 == path2
        assert path1 == combine(F, translation(t, 0), G, translation(0, t))


def test_commutator(p):
    # Central extension model for the square orientation convention.
    def mul(x, y):
        i, j, k = x
        a, b, c = y
        return (i+a) % p, (j+b) % p, (k+c+i*b) % p

    A, B, kappa = (1, 0, 0), (0, 1, 0), (0, 0, 1)
    assert mul(A, B) == mul(kappa, mul(B, A))
    assert mul(mul(mul(A, B), (-1, 0, 0)), (0, -1, 0)) == kappa
    x = (0, 0, 0)
    for i in range(1, p+1):
        x = mul(x, kappa)
        assert (x == (0, 0, 0)) == (i == p)
    # The positive shift of a half-product loses its bottom copy.
    # Keep the far truncation boundary out of the comparison interval.
    for m in (p, 2*p, 3*p+1):
        c = Counter(range(1, m+1))
        c.subtract(range(m))
        assert {i: v for i, v in c.items() if v} == {0: -1, m: 1}
    exchange = (p-1) % 2
    assert (p*exchange) % 2 == 0


def test_triangular():
    # Row labels for the sequence of ordered cuts. Each leading cut has
    # distinct shortened labels, and excludes all later leading blocks.
    for depth, cardinality in [(1, 6), (2, 4), (3, 1)]:
        labels = list(combinations(range(4), depth+1))
        assert len(labels) == cardinality
        while labels:
            i = labels[0][0]
            first = [I[1:] for I in labels if I[0] == i]
            assert len(set(first)) == len(first)
            labels = [I for I in labels if I[0] != i]
            assert all(i not in I for I in labels)


def omega(v, w):
    return (3*(v[0]*w[1]-v[1]*w[0]) + 2*(v[2]*w[3]-v[3]*w[2]))


def test_periods():
    # Order is (base x, base y, height s, meridian theta).
    tangents = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 0, 1)]
    z = (0, 0, Q(7, 4), 0)
    for ints in product(range(-3, 4), repeat=4):
        v = tuple(Q(a, 5) for a in ints)
        periods = []
        for w in tangents:
            shifted = tuple(a+b for a, b in zip(v, z))
            assert omega(shifted, w)-omega(z, w) == omega(v, w)
            periods.append(omega(v, w))
        assert (not any(periods)) == (not any(v[:3]))


if __name__ == "__main__":
    test_composition()
    for prime in (2, 3, 5, 7, 11, 13):
        test_commutator(prime)
    test_triangular()
    test_periods()
    print("PASS: cut signs, central extension, translation corrections, annular periods")
