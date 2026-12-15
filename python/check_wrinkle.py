"""Exact algebra for note 8. Run with python -B python/check_wrinkle.py.

Checks local identities and homological data. The existence of a smooth
Morse family and the use of McDuff's theorem are mathematical arguments.
"""
import sympy as S

s, x, y, z, a, d = S.symbols("s x y z a d", real=True)
coords = (s, x, y, z)


def differential(alpha):
    return S.Matrix(4, 4, lambda i, j: S.diff(alpha[j], coords[i])
                    - S.diff(alpha[i], coords[j]))


def pfaffian(w):
    return S.expand(w[0,1]*w[2,3] - w[0,2]*w[1,3] + w[0,3]*w[1,2])


def local():
    h = x*x+s*s-a
    f = x**3/3 + (s*s-a)*x+(y*y-z*z)/2
    w = differential([-f, d*y*z, 0, d*h*y])
    q = h*h+(1-2*x)*y*y+z*z
    assert S.simplify(pfaffian(w)-d*(q-2*d*s*y*z)) == 0
    assert S.diff(pfaffian(w), d).subs(d, 0) == S.expand(q)
    assert S.simplify(q-2*d*s*y*z - (h*h+(1-2*x-d*d*s*s)*y*y+(z-d*s*y)**2)) == 0
    # The crossing disk area is determined by the primitive on its rim.
    r, R = S.symbols("r R", positive=True)
    area = S.integrate(2*S.pi*r*(r**2-a), (r,0,R))
    assert S.simplify(area-S.pi*R**2*(R**2/2-a)) == 0
    assert S.simplify(area.subs(R**2,a)+S.pi*a**2/2) == 0


def front():
    R, L, v = S.symbols("R L v", positive=True)
    curve = lambda u: u**3/3-L*u
    assert S.simplify(curve(-S.sqrt(L))-curve(S.sqrt(L))-4*L**S.Rational(3,2)/3) == 0
    first = R**2-v*v
    second = R**2-(v-3*R/2)**2
    assert first.subs(v,3*R/4) == second.subs(v,3*R/4) == 7*R**2/16
    assert S.diff(first-second, v) == -3*R
    assert first.subs(v,R) == 0 and second.subs(v,R) == 3*R**2/4
    # On the cubic part of a one-dimensional cancellation with parameter u.
    u, e = S.symbols("u e", real=True)
    new_height = (1-u)*curve(x)+u*e*x
    assert S.simplify(S.diff(new_height, x).subs({x:0, u:L/(L+e)})) == 0
    assert S.simplify(S.diff(new_height,x,3).subs(u,L/(L+e))-2*e/(L+e)) == 0


def homology():
    # Horizontal and vertical circles on a torus, orientation chosen
    # so each horizontal/vertical intersection has sign +1.
    incidence = S.ones(2,2)
    assert incidence.rank() == 1
    for i in range(2):
        j = 1-i
        rest = incidence[j,j]-incidence[j,i]*incidence[i,j]/incidence[i,i]
        assert rest == 0
    b1_cap = 2-incidence.rank()
    b1_y = b1_cap+1
    b1_product = b1_y+1
    assert (b1_cap, b1_y, b1_product) == (1,2,3)


if __name__ == "__main__":
    local()
    front()
    homology()
    print("PASS wrinkle Pfaffian, disk action, front crossings, cubic death and integral incidence ranks")
