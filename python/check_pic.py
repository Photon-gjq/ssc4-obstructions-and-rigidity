"""Exact normalizations in Notes 121 and 122. No assertion about a Ricci flow."""
from math import gcd
from sympy import Matrix, Rational, diag, eye, expand, log, simplify, symbols


def check_eigenvalues():
    a, b, c, r = symbols("a b c r")
    # Unit sectional curvature operator has eigenvalue 1, scalar 12.
    w = diag(a, b, -a - b)
    A = w + (r / 12) * eye(3)
    for i in range(3):
        assert expand(A.trace() - A[i, i] - (r - 6 * w[i, i]) / 6) == 0
    # Product R x S^3, unit sphere. Diagonal curvature in pairs 01,23 etc.
    H = Matrix([[1, 1], [1, -1]])
    blk = H.T * diag(0, 1) * H / 2
    assert blk[0, 0] == blk[1, 1] == Rational(6, 12)
    B = Matrix(3, 3, symbols("b:9"))
    d = diag(a, b, c)
    Q = 2 * (d**2 + B * B.T + 2 * d.cofactor_matrix())
    assert expand(Q[0, 0] + Q[1, 1] -
                  2 * (a*a + b*b + 2*c*(a+b)
                       + sum(z*z for z in list(B)[:6]))) == 0
    # Scalar curvature evolution on the round sphere.
    assert Q.subs({a: 1, b: 1, c: 1, **{v: 0 for v in B}}) == 6*eye(3)
    # At a double zero: second derivative of the top eigenvalue by its
    # simple implicit root. h accounts for the full Hessian on that line.
    x, y, z, h, t, l = symbols("x y z h t l")
    D = diag(0, 0, c) + t*Matrix([[1, 2, x], [2, 3, y], [x, y, z]])
    D[2, 2] += t*t*h/2
    p = (D - (c + t*z + t*t*l/2)*eye(3)).det().expand()
    assert p.coeff(t, 1) == 0
    assert simplify(p.coeff(t, 2).subs(l, h+2*(x*x+y*y)/c)) == 0


def check_conformal():
    from sympy import Function, diff
    x, R, w = symbols("x R w")
    u = Function("u")(x)
    # Check each coordinate in a normal frame.
    f = log(u)
    scalar = (R-6*diff(f, x, 2)-6*diff(f, x)**2)/u**2
    assert simplify((scalar-6*w/u**2)*u**3 - ((R-6*w)*u - 6*diff(u, x, 2))) == 0


def check_decks():
    n = 0
    for m in range(2, 81):
        for k in range(-2*m, 2*m+1):
            for N in [5, 7, 19, 62]:
                step = N*m + k
                assert step > 0
                assert step % m == k % m
                assert m//gcd(step, m) == m//gcd(k, m)
                # Sum of the integral carries of the k-step permutation.
                assert sum((i+k)//m for i in range(m)) == k
                n += 1
    return n


if __name__ == "__main__":
    check_eigenvalues()
    check_conformal()
    print("Conformal, block and Hessian identities passed.", check_decks(), "deck tests.")
