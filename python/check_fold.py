"""Check the fold identities in note 7 by symbolic exterior calculus.

Run with python -B python/check_fold.py. Only SymPy is needed.
Indices refer to the ordered coordinates (s,x,y,z).
"""
import sympy as sp

s, x, y, z = xyz = sp.symbols("s x y z", real=True)
delta = sp.symbols("delta", positive=True)
X = sp.Function("X")(x, y, z)


def d_one(potential, coordinates=xyz):
    n = len(coordinates)
    return sp.Matrix(n, n, lambda i, j: sp.diff(potential[j], coordinates[i])
                     - sp.diff(potential[i], coordinates[j]))


def pfaff(m):
    return sp.factor(m[0, 1]*m[2, 3] - m[0, 2]*m[1, 3] + m[0, 3]*m[1, 2])


def plus(m):
    return sp.Matrix([m[0, 1]+m[2, 3], m[0, 2]+m[3, 1], m[0, 3]+m[1, 2]])


def fold(lon):
    dlon = sp.Matrix([sp.diff(lon, a) for a in xyz])
    ds = sp.Matrix([1, 0, 0, 0])
    dy = sp.Matrix([0, 0, 1, 0])
    q = (lon**2 + y**2)/2 - z**2
    return -q*ds + delta*z*(y*dlon-lon*dy)


def main():
    original = d_one(fold(x))
    pulled = d_one(fold(X))
    J = sp.Matrix([s, X, y, z]).jacobian(xyz)
    composed = J.T * original.subs(x, X) * J
    assert (pulled-composed).applyfunc(sp.simplify) == sp.zeros(4)
    assert pfaff(original) == delta*(x**2 + y**2 + 4*z**2)
    assert sp.simplify(pfaff(pulled) - delta*X.diff(x)*(X**2+y**2+4*z**2)) == 0
    assert sp.simplify(plus(original) - (1+delta)*sp.Matrix([x, y, -2*z])) == sp.zeros(3, 1)
    assert sp.simplify(plus(pulled).subs(delta, 0) -
                       sp.Matrix([X*X.diff(x), y+X*X.diff(y), -2*z+X*X.diff(z)])) == sp.zeros(3, 1)
    # Crossing in the oriented parameter cylinder (r,y,z).
    r, d, e = sp.symbols("r d e", positive=True)
    xx = sp.sqrt(d**2-y**2+2*z**2)
    phi = sp.Function("phi")
    A = sp.Matrix([(1-r)*xx + r*phi(xx), y, -2*z])
    determinant = A.jacobian([r, y, z]).det().subs({y: 0, z: 0}).subs(phi(d), -e)
    assert sp.simplify(determinant-2*(d+e)) == 0
    # The area difference on the outgoing disk is an exact relative two-form.
    # Its primitive difference is identically zero for X=x on an outer annulus.
    U = sp.Function("U")(y, z)
    disk = sp.Matrix([s, xx, y, z])
    pull = disk.jacobian([y, z])
    def on_disk(l):
        vector = sp.Matrix([sp.diff(l, a) for a in (y,z)])
        return delta*z*(y*vector-l*sp.Matrix([1,0]))
    old_form = pull.T * original.subs(x, xx) * pull
    new_pull = sp.Matrix([s, U, y, z]).jacobian([y,z])
    new_form = new_pull.T * original.subs(x, U) * new_pull
    assert (new_form-old_form-d_one(on_disk(U)-on_disk(xx), (y,z))).applyfunc(sp.simplify) == sp.zeros(2)
    print("PASS fold pullback, Pfaffians, self-dual coordinates, oriented crossing, relative area identity")


if __name__ == "__main__":
    main()
