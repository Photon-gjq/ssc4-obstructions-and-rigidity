"""Exact normalizations and polynomial identities in Note 58. No PDE claim."""
from fractions import Fraction as F
from math import comb, factorial
from itertools import product


def difference(function, order, at=0):
    return sum((-1)**(order-i)*comb(order, i)*function(at+i)
               for i in range(order+1))


def linear(function, degree, at=0):
    # d binomial(t,k)/dt at 0 equals (-1)^(k-1)/k.
    return sum(F((-1)**(k-1), k)*difference(function, k, at)
               for k in range(1, degree+1))


def main():
    # All energies measured in pi^2.  If |mu|^2 >= |psi|^4/a,
    # then 4D <= sqrt(a)*S*sqrt(D)/4.
    slope = lambda a: F(a, 256)
    c = F(4)/slope(24)
    assert c == F(128, 3) and 3*c == 128
    assert 4*c == F(512, 3)
    assert (4*F(1,2)-1)/8 == F(1,8)
    assert F(12)/slope(8) == 384 > 4*c
    for r in range(1,41):
        for q in range(r-1,100):
            assert (r+2)*c <= F(4*(3+q))/slope(24)
        assert (r+2)*c == F(4*(3+r-1))/slope(24)

    cases = 0
    for d in range(1,11):
        for x, a, b in product(range(-2,3), repeat=3):
            ray = lambda v: lambda t: F((x+t*v)**d, d+2)
            assert linear(ray(a+b),d) == linear(ray(a),d)+linear(ray(b),d)
            assert linear(ray(a),d) == F(a*d*x**(d-1), d+2)
            assert difference(ray(a),d) == F(factorial(d)*a**d,d+2)
            assert difference(ray(a),d+1)==0
            assert ray(-a)(x)==ray(a)(-x)
            cases += 1
    for i,j in product(range(6), repeat=2):
        fun = lambda x,y: x**i*y**j
        for r in range(1,10):
            for k in range(r+1):
                delta = difference(lambda x: difference(
                    lambda y: fun(x,y),r-k),k)
                if i+j<r or i<k or j<r-k:
                    assert delta==0
                if (i,j)==(k,r-k):
                    assert delta==factorial(i)*factorial(j)
    print("Airy energy thresholds, mixed differences and",cases,
          "linearization tests passed.")


if __name__ == "__main__":
    main()
