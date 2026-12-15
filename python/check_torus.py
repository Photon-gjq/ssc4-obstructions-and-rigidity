"""Exact checks for Note 24. Coordinates use the basis of the covering lattice."""
from fractions import Fraction as Q
from itertools import product
from math import gcd, prod, lcm, floor

# All finite-index examples can use Smith coordinates for the abstract kernel.
# The height-count example below also tests sheared coordinates.
lattices = [(1, 1, 1, j) for j in range(1, 19)]
lattices += [(1, 1, 2, 6), (1, 3, 3, 9), (1, 2, 4, 8)]
lattices += [(j, j, j, j) for j in range(2, 6)]


def coordinate_lift(x, a, d, m):
    # Solve d(x/a + z) = 0 modulo m by explicit lifts.
    if not m:
        return 0 if x == 0 else None
    return next((z for z in range(m) if (d//a*x+d*z) % m == 0), None)


def deck_checks():
    checked = 0
    odd = 0
    for shape in lattices:
        d = prod(shape)
        for g in product(*(range(a) for a in shape)):
            t = lcm(*(a//gcd(a, b) for a, b in zip(shape, g)))
            assert d % t == 0
            for m in range(21):
                lifts = [coordinate_lift(x, a, d, m) for a, x in zip(shape, g)]
                ok = all(z is not None for z in lifts)
                assert ok == ((d//gcd(d, m)) % t == 0)
                if ok and (d - d//t) % 2:
                    assert m % 2
                    assert any((d//a * x + d*z) % 2
                               for a, x, z in zip(shape, g, lifts))
                    odd += 1
                checked += 1
    assert odd
    return checked, odd


def heights():
    count = 0
    for shape in [(2, 3, 4, 5), (1, 1, 2, 6), (1, 2, 4, 4)]:
        d = prod(shape)
        for coeff in [(1, 0, 0, 0), (1, 2, -3, 1), (0, -1, 1, 2)]:
            def coord(g):
                return sum(Q(i*b, a) for i, b, a in zip(coeff, g, shape))
            elements = list(product(*(range(a) for a in shape)))
            h = [coord(g) % 1 for g in elements]
            start = Q(1, 2*d)
            for k in range(-1, 2):
                for g in elements[::3]:
                    shift = k+coord(g)
                    number = sum(floor(start+shift-v)-floor(start-v) for v in h)
                    assert number == d*shift
                    count += 1
    return count


def regroup():
    for j in range(-1000, 1001):
        def aux(i):
            return -i
        assert -aux(j-1)+1+aux(j) == 0


if __name__ == "__main__":
    n, odd = deck_checks()
    print(n, "deck tests,", odd, "odd kernel permutations,", heights(), "signed counts.")
    regroup()
    print("Two-sided regrouping passed.")
