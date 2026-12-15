"""Rational piecewise linear checks for the two cut descriptions in Note 93.

No inference about smooth filling classes is made from these models.
"""
from fractions import Fraction as Q
from itertools import product


def rho(t):
    return min(Q(1), max(Q(0), (t+1)/2))


def wiggle(t):
    z = t % 1
    return 2*min(z, 1-z)-Q(1, 2)


def g(q):
    x, b = q
    x += wiggle(b)
    b += wiggle(x)
    return x, b


def inverse(q):
    x, b = q
    b -= wiggle(x)
    x -= wiggle(b)
    return x, b


def step_b(b):
    return b+rho(b)


def inverse_step_b(b):
    return b if b < -1 else (b-1 if b > 2 else (2*b-1)/3)


def extend(f, b, n, m):
    i = (b+Q(n, 2)) // n
    return f(b-n*i)+i*m


def transition(q, n, wrapped):
    x, b = inverse(q)
    b = extend(inverse_step_b, b, n+1, n) if wrapped else inverse_step_b(b)
    x, b = g((x, b))
    b = extend(step_b, b, n, n+1) if wrapped else step_b(b)
    return x, b


def separated(q, n):
    x, b = inverse(q)
    x, b = g((x, b-rho(x-10)))
    return x, b+n+rho(x+10)


def verify():
    normal = gaps = 0
    for n in (12, 13, 18, 23):
        for i, j in product(range(-7, 8), range(-6*(n+1), 6*(n+1)+1)):
            q = (Q(i, 7), Q(j, 12))
            assert inverse(g(q)) == g(inverse(q)) == q
            assert transition(q, n, True) == transition(q, n, False)
            if abs(q[1]) >= 4:
                assert transition(q, n, True) == q
            normal += 1
        for i, j in product(range(-152, 153), range(13)):
            x, b = Q(i, 8), Q(j, 13)
            q = (x, b)
            p = separated(q, n)
            if x <= -4:
                assert p == (x, b+n+rho(x+10))
            elif x <= 4:
                assert p == (x, b+n+1)
            elif x <= 15:
                a, c = inverse(q)
                assert p == g((a, c+n+1-rho(a-10)))
            else:
                assert p == (x, b+n)
            gaps += 1
    return normal, gaps


if __name__ == "__main__":
    print("period changes and separated steps", verify())
