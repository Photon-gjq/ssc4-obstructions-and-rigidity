"""Exact checks for Note 66. The topological arguments are separate."""
from fractions import Fraction
from math import gcd
from random import Random
from sympy import Matrix, eye, primerange


def main():
    rng = Random(166)
    mat = lambda r,c: Matrix(r,c,[rng.randrange(-4,5) for _ in range(r*c)])
    cases = 0
    while cases<75:
        A=mat(4,4)
        if not A.det():
            continue
        B=mat(4,4)
        a=mat(4,1)
        if a.is_zero_matrix:
            continue
        U=A.inv()
        v=U.T*a
        # Differentiate the defining equation A^T v = a.
        L=B*U
        w=-L.T*v
        assert A.T*w+B.T*v==Matrix.zeros(4,1)
        P=eye(4)-v*v.T/(v.T*v)[0]
        assert P*P==P and (v.T*P*w)[0]==0
        assert ((P*w).dot(P*w) <= (L.T*L).trace()*v.dot(v))
        cases+=1
    count=0
    for p in primerange(2,50):
        for l in range(1,41):
            n=1+l*p
            assert gcd(p,n)==1 and (n-1)%p==0
            # Infinite longitudinal group in units of A. The new
            # longitude D is pn, and the new generator A' is n.
            assert p*(p*l+1)==p*n
            for k in range(1,p):
                assert (n*k) % p==k
                assert (Fraction(k,p)+l*k)/n==Fraction(k,p)
                assert (n*k)%(p*n)!=0
                count+=1
            for r in range(1,6):
                energy=Fraction(n*n**r,n**4)
                assert energy==Fraction(n)**(r-3)
                assert (energy<1)==(r<3)
                assert (energy==1)==(r==3)
    print(cases,"normal checks and",count,"power and covering checks passed.")


if __name__=="__main__":
    main()
