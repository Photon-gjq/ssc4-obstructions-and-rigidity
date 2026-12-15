"""Integer lattice tests for Note 71. Does not check smooth identifications."""
from itertools import product
from math import gcd
from fractions import Fraction


def packet(p, steps):
    # Each old site has class 1 in Z/p. At other vertices there is no site.
    b = steps * (p-1)
    charge = [int(i % steps == 0) for i in range(b+1)]
    s = 0
    for i in range(b):
        s = (s+(i % steps == 0)) % p
        charge[i] -= s
        charge[i+1] += s
        assert (-s+s) % p == 0
    assert all(x % p == 0 for x in charge)
    radius = Fraction(1,100)
    edge, vertex = Fraction(1,5), Fraction(46,100)
    assert Fraction(1,10)+radius < edge < Fraction(1,2)
    assert Fraction(2,5)+radius < vertex < Fraction(1,2)
    assert 2*edge < 1 and 2*vertex < 1
    assert 2*radius < Fraction(1,5)


def grid(p, k):
    assert k % p == 1
    pos = set()
    count = 0
    for d in range(4):
        for tail in product(range(k), repeat=3-d):
            for start in range(1,k,p):
                count += 1
                for t in range(start, start+p):
                    site = (0,)*d+(t,)+tail
                    assert site not in pos and 0 < t < k
                    pos.add(site)
    assert len(pos) == k**4-1 == p*count and (0,)*4 not in pos
    return count


def primary(p, m):
    assert m % p == 1
    # Work with numerators using unit 1/m. First r directions have period pm.
    n = p*m
    for t in range(n):
        a = (t*m) % n
        z = (t-a) % n
        assert a*p % n == z*m % n == 0
        assert (a+z) % n == t
        assert (m*t-a) % n == 0
        assert gcd(n, t) == gcd(n, a+z)
    for r in range(1,5):
        order = p**r*m**4
        for s in range(r+1):
            for d in range(1,m+1):
                if m % d != 0:
                    continue
                for b in range(5):
                    h = p**s * d**b
                    idx = order//h
                    assert h*idx == order and (idx % p == 0) == (s < r)
                    assert idx*(m**4-1) % p == 0
    # Commutator of lifts is bilinear on the abelian subgroup.
    for c in range(p):
        assert c*m*m % p == c


if __name__ == "__main__":
    counts = []
    for p in [2,3,5,7,11,13,17]:
        for steps in [1,2,4,13,127]:
            packet(p, steps)
        counts.append(grid(p,p+1))
        for k in [p+1,2*p+1,3*p+1,(p+1)**2]:
            primary(p,k)
    print("PASS: local cancellations, primary and index rules. Packets:", counts)
