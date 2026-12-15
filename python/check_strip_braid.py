"""Finite coordinate checks for the strip commutator and separated passages.

The proof of homotopy and the spin argument in Note 91 are geometric.
No samples can substitute for those arguments.
"""
from fractions import Fraction as Q
from itertools import product, combinations
from random import Random


def turn(path):
    """Winding via signed crossings of the positive horizontal ray."""
    ans = 0
    assert path[0] == path[-1]
    for (x, y), (u, v) in zip(path, path[1:]):
        cross = x*v - y*u
        if not cross:
            assert x*u+y*v > 0
        if y <= 0 < v and cross > 0:
            ans += 1
        if v <= 0 < y and cross < 0:
            ans -= 1
    return ans


def configuration(x0, y0, width):
    a = {('A', i): (0, y0+i) for i in range(-6, 6)}
    b = {('B', i): (x0+i, 0) for i in range(-6, 6)}
    am = {('a', i): (width, y0+i) for i in range(-6, 6)}
    bm = {('b', i): (x0+i, width) for i in range(-6, 6)}
    initial = {**a, **b, **am, **bm}
    configs = []
    for s, t in ((0, 0), (1, 0), (1, 1), (0, 1), (0, 0)):
        configs.append({i: (x-(t if i in b else 0), y-(s if i in a else 0))
                        for i, (x, y) in initial.items()})
    active = {}
    for i, j in combinations(initial, 2):
        path = [(c[i][0]-c[j][0], c[i][1]-c[j][1]) for c in configs]
        w = turn(path)
        if w:
            active[i, j] = w
    assert active == {(('A', 0), ('B', 0)): 1}
    return len(initial)*(len(initial)-1)//2


def shear(x, y, truncate=False):
    def rate(a, b):
        return max(0, min(1, 2-32*abs(a))) * (
            max(0, min(1, 13-abs(b))) if truncate else 1)
    y -= rate(x, y)
    x -= rate(y, x)
    y += rate(x, y)
    x += rate(y, x)
    # The four displayed translations use the Euler endpoint outside the
    # transition of the large cutoff. Within it we instead use exact flows
    # in compare_flows() below. The formula here is for the uncut strips.
    return x, y


def compare_flows():
    # Use a plateau large enough that all sampled transition rates at a
    # nonzero lane are exactly 0 or 1 for the *large* cutoff. The small
    # transverse lane can have arbitrarily fractional speed.
    rng = Random(91)
    count = 0
    for x, y in product(range(-30, 31), repeat=2):
        if 9 <= abs(x) <= 16 or 9 <= abs(y) <= 16:
            continue
        x += Q(rng.randint(-9, 9), 160)
        y += Q(rng.randint(-9, 9), 160)
        assert shear(x, y) == shear(x, y, True)
        if abs(x) > 4 or abs(y) > 4:
            assert shear(x, y) == (x, y)
        count += 1
    return count


def passages():
    count = 0
    for h, a, b in product(range(1, 9), repeat=3):
        small, large = Q(1, a+3), b+1
        # Difference (radius1-radius2, height1-height2)
        half = [(0, 2*h), (0, h), (small-large, h),
                (small-large, -h), (0, -h), (0, -2*h)]
        path = half + [(-x, -y) for x, y in half[1:]]
        assert turn(path) == 1
        count += 1
    return count


if __name__ == "__main__":
    tests = sum(configuration(Q(i, 8), Q(j, 8), Q(1, 16))
                for i, j in product(range(2, 7), repeat=2))
    print(tests, "pair windings,", compare_flows(), "plateau samples,",
          passages(), "round passage pairs")
