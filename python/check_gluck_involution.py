"""Boundary signs, circle monodromy and finite charge contraction in Note 124."""
from math import gcd
from sympy import Matrix, diag, eye, zeros


def rotations():
    i, k = (0, 1, 0, 0), (0, 0, 0, 1)

    def mult(a, b):
        w, x, y, z = a
        d, e, f, g = b
        return (w*d-x*e-y*f-z*g, w*e+x*d+y*g-z*f,
                w*f-x*g+y*d+z*e, w*g+x*f-y*e+z*d)
    assert mult(i, i) == mult(k, k) == (-1, 0, 0, 0)
    assert mult(i, k) == tuple(-u for u in mult(k, i))
    J, K = diag(1, -1, -1), diag(-1, -1, 1)
    assert J*K == K*J and J**2 == eye(3)
    for u in range(-12, 13):
        for v in range(1, 9):
            if gcd(u, v) != 1:
                continue
            r = Matrix([[v*v-u*u, -2*v*u, 0],
                        [2*v*u, v*v-u*u, 0], [0, 0, v*v+u*u]])/(u*u+v*v)
            assert r.T*J*r == r.T**2*J and (r.T*J*r)**2 == eye(3)


def filtered():
    # Each (q,p) has a pair with ordinary form degrees d,d+1.
    # q is a positive-charge variable of degree -4, p of degree 2.
    # Changes in d cancel those shifts in the total degree.
    S = [(q, p, j) for q in range(3) for p in range(2)
         for j in [0, 1]]
    n = len(S)
    deg = lambda q, p, j: 2+4*q-2*p+j
    assert all(0 <= deg(*s) <= 12 for s in S)
    d, h, V = zeros(n), zeros(n), zeros(n)
    for l, (q, p, j) in enumerate(S):
        if j == 0:
            d[l+1, l] = h[l, l+1] = 1
        for i, (a, b, k) in enumerate(S):
            if k == j and (a == q+1 or (a == q and b == p+1)):
                V[i, l] = (i+1)*(l+2)*(1-2*k)
                assert deg(a, b, k)-4*a+2*b == deg(q, p, j)-4*q+2*p
    D = (eye(n)+V)*d*(eye(n)+V).inv()
    assert D**2 == zeros(n) and D != d
    W = D*h+h*D-eye(n)
    assert W**3 != zeros(n) and W**6 == zeros(n)
    inv = sum(((-W)**i for i in range(6)), zeros(n))
    H = h*inv
    assert H != h and D*H+H*D == eye(n)
    assert D*H*D == D
    return n


if __name__ == "__main__":
    rotations()
    print("Half turns and filtered contraction passed, anti-sector dimension", filtered())
