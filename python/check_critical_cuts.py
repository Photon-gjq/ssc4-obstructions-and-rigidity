"""Exact tests for Note 72. Rational adapted frames for general Jacobians."""
from random import Random
from fractions import Fraction as F
from sympy import Matrix, eye, zeros


def tangent_checks():
    rng = Random(7272)

    def mat(n, m):
        return Matrix(n, m, lambda i,j: rng.randint(-4,4))

    def sym():
        m = mat(3,3)
        return m+m.T

    count = 0
    for _ in range(160):
        C = mat(3,3)
        if C.det() == 0:
            continue
        if C.det() < 0:
            C[:,0] = -C[:,0]
        s = F(rng.randint(1,8), rng.randint(1,8))
        J = zeros(4,4)
        J[:3,:3] = C
        J[:3,3] = mat(3,1)
        J[3,3] = 1/s
        d = J.det()
        n = eye(4)[:,3]
        M = J.inv()
        assert M.T*n == s*n
        assert C.det() == d*s
        Q, B = sym(), sym()
        # In these bases n and nu are both the last unit vector.
        # Tangent variation of normalized J^{-T} n
        Dnu = (eye(4)-n*n.T)*M.T*(B/s-Q).col_join(zeros(1,3))
        assert C.T*Dnu[:3,:] == B/s-Q
        assert Dnu[:3,:].det() == (B/s-Q).det()/(d*s)
        # Build full Hessians in these bases, all with tangential symmetry.
        vals = []
        for k in range(4):
            S = mat(4,4)
            vals.append(S+S.T)
        vals[3][:3,:3] = Q
        W = M[:,:3]
        Qprime = -sum((M[3,k]*W.T*vals[k]*W for k in range(4)), zeros(3,3))
        assert C.T*Qprime*C == -s*Q
        assert Qprime.det() == -s*Q.det()/d**2
        assert Q.det()/(d*s) == -d*Qprime.det()/s**2
        count += 1
    return count


def constants():
    delta = F(1,40)
    R = 1+2*delta
    pi_upper = F(22,7)
    beta = 4*pi_upper*delta/(1-2*delta)
    assert beta < F(1,3)
    assert pi_upper**2*R**3/(2*delta**3) < 25**4
    assert F(101,100)**10 < F(111,100)
    t = F(1,1000)
    bound = R*(625*t**3 + 625*t**2*F(111,100)
               + F(25**3,3)*t*F(111,100)
               + F(1,27)*(81+8*25**4*t**3))
    assert bound < 10
    return bound


if __name__ == "__main__":
    print("PASS:", tangent_checks(), "matrices. Upper bound on 2 pi^2",
          "under smallness assumption:", constants(), "< 10")
