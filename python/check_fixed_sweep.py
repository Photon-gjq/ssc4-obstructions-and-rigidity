"""Finite checks for Notes 268-269. No geometric realization is assumed.

Verify the projection despite eventual terms, integral sweep interpolation,
sheet permutations including composite degrees, and cubical side signs.
"""
from itertools import product
from math import gcd


def add(a, b, modulus, cutoff):
    return ((a[0]+b[0]) % modulus, (a[1]+b[1]) % modulus,
            (a[2]+b[2]) % cutoff)


def multiply(k, a, modulus, cutoff):
    return (k*a[0] % modulus, k*a[1] % modulus, k*a[2] % cutoff)


def test_projection():
    # The error is represented here as a vector over F_2 supported at
    # integer levels 1 through bound. L_n takes v_i to the old v_(in).
    bound = 6
    cutoff = 1 << bound

    def lift(n, a, mod):
        v = sum(((a[2] >> (k*n-1)) & 1) << (k-1)
                for k in range(1, bound//n+1))
        return (a[0], n*a[1] % mod, v)

    count = 0
    for mod in range(2, 13):
        for a in product(range(mod), range(mod), range(cutoff)):
            for k, l in [(2, 3), (2, 2), (1, 7), (3, 5)]:
                assert lift(k, lift(l, a, mod), mod) == lift(k*l, a, mod)
            h = lift(bound+1, a, mod)
            R = add(multiply(2, h, mod, cutoff),
                    multiply(-1, lift(2, h, mod), mod, cutoff), mod, cutoff)
            assert R == (a[0], 0, 0)
            assert (lift(2, a, mod) == a) == (R == a)
            count += 1
    return count


def test_sweeps():
    count = 0
    allowed = 0
    for mod in range(2, 37):
        # w-R(w) = h. Hypothesis is the equality at consecutive late n.
        for h, d in product(range(mod), repeat=2):
            late = 11 + mod
            fits = all((n*h-n*n*d) % mod == 0 for n in range(late, late+3))
            assert fits == (h == d and 2*d % mod == 0)
            count += 1
            if not fits:
                continue
            for m in range(2, 25):
                for w in range(mod):
                    r = (w-h) % mod
                    if m*w % mod or m*r % mod:
                        continue
                    assert (r+m*d) % mod == r
                    allowed += 1
    return count, allowed


def test_grid_signs():
    count = 0
    for m in range(2, 49):
        step = [(a+1) % m for a in range(m)]
        inversions = sum(step[i] > step[j] for i in range(m) for j in range(i+1, m))
        assert inversions == m-1
        assert sum(1 for i in range(m) if step[i] < i) == 1
        for k in range(1, m):
            assert sum((a+k)//m for a in range(m)) == k
            # Count cycles without relying on the gcd formula.
            seen = set()
            cycles = 0
            for i in range(m):
                if i in seen:
                    continue
                cycles += 1
                while i not in seen:
                    seen.add(i)
                    i = (i+k) % m
            assert cycles == gcd(k, m)
            assert (m-cycles-k*(m-1)) % 2 == 0
            count += 1
    # t is the first cube parameter. Side orientations differ from
    # dt followed by the old boundary orientation by a minus sign.
    for k in (2, 3):
        for j, endpoint in product(range(k), (-1, 1)):
            old = endpoint * (-1)**j
            new = endpoint * (-1)**(j+1)
            assert new == -old
    assert (-1)**3 == -1
    return count


if __name__ == "__main__":
    print("projector inputs", test_projection())
    print("sweep pairs and compatible finite-order instances", test_sweeps())
    print("nonidentity cyclic powers", test_grid_signs())
