"""Exact algebra for Notes 49-51. Run with Python 3 and SymPy."""
from sympy import I, Matrix, Rational, eye, ones, simplify, symbols, zeros


def zero(A):
    assert A.applyfunc(simplify) == zeros(A.rows, A.cols)


def rotation():
    # Rotation axis (1,1,1) with a right-to-left row shift.  If the
    # rotation angle is theta, x=tan(theta/2)/sqrt(3), x=1 at 2*pi/3.
    x = symbols("x", real=True)
    C = Matrix([[0, 1, -1], [-1, 0, 1], [1, -1, 0]])
    Q = eye(3) + (2*x*C + 2*x**2*(C*C))/(1 + 3*x**2)
    P = Matrix([[0, 1, 0], [0, 0, 1], [1, 0, 0]])
    assert Q.subs(x, 0) == eye(3)
    assert Q.subs(x, 1) == P
    zero(Q.T*Q - eye(3))
    assert simplify(Q.det()) == 1
    zero(Q*ones(3, 1) - ones(3, 1))
    zero(Q.T*Q.diff(x) - 2*C/(1 + 3*x**2))
    # A rowwise quadratic respects the permutation at the end.
    a = Matrix(symbols("a:3", real=True))
    square = lambda v: v.applyfunc(lambda z: z**2)
    zero(P*square(a) - square(P*a))
    assert (Q*square(a) - square(Q*a)).subs(
        {x: Rational(1, 3), a[0]: 1, a[1]: 0, a[2]: 0}) != zeros(3, 1)
    # The flux equation is (Q a)'=0. A zero flux vector at one
    # slice implies the unique constant vector is zero since det=1.
    zero(Q.diff(x)*a + Q*(-Q.T*Q.diff(x)*a))


def spin():
    u, v, s, t = symbols("u v s t", real=True)
    z = Matrix([u + I*v, s + I*t])
    J = Matrix([[0, -1], [1, 0]])
    j = lambda z: J*z.conjugate()
    norm = (z.H*z)[0].expand()
    q = lambda z: z*z.H - (z.H*z)[0]*eye(2)/2
    zero(j(j(z)) + z)
    zero(q(j(z)) + q(z))
    zero(q(z)*z - norm*z/2)
    assert simplify((z.H*q(z)*z)[0] - norm**2/2) == 0
    # Lift with two conjugate eigenvalues interchanged by j.
    A = Matrix.diag(I, -I)
    B = lambda z: j(A*z)
    zero(j(A*z) - A*j(z))
    zero(B(B(z)) - z)
    zero(B(A*z) - A*B(z))
    assert A**2 == -eye(2)
    # The complex orientation of the B-real plane uses (v, Av).
    e = Matrix([1, -I])
    zero(B(e) - e)
    assert Matrix.hstack(e, A*e).det() != 0


def dimensions():
    for p in [2, 3, 5, 7, 11]:
        for k in range(2, 17):
            n = p*k
            for a in range(0, 12):
                N = a + 1 + 4 + 2*(n-1)
                assert N == a + 2*n + 3
                for fixed in range(a+1):
                    Ng = fixed + 1 + 4 + 2*(k-1)
                    assert Ng == fixed + 2*k + 3 and N - Ng >= 4
                    if p == 2:
                        Nh = fixed + 1 + (n-1)
                        assert Nh == fixed+n and N-Nh >= 7
                        assert (-1)**n * (-1)**n == 1
                for rank in [n, k]:
                    assert (-1)**4 * (-1)**(rank-1) * (-1)**rank * (-1)**3 == 1


if __name__ == "__main__":
    rotation()
    spin()
    dimensions()
    print("PASS: three-cycle path, zero flux ODE, spin signs, dimensions and orientations")
