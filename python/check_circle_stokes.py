"""Finite graded orientation and Stokes checks for Note 129. No PDE input."""
from sympy import diag, eye, kronecker_product as tensor, zeros


def perm(before, after, parity):
    """Sign between orientations. List the individual odd blocks explicitly."""
    assert sorted(before) == sorted(after)
    items = [after.index(a) for a in before if parity[a]]
    return (-1)**sum(i > j for k, i in enumerate(items) for j in items[k+1:])


def faces():
    # x is fixed exterior, c is reduced cylinder, t is the removed translation.
    # h, g stand for matching and diagonal frame, z for a path.
    parity = dict(x=0, c=1, t=1, h=0, g=0, z=1, a=1, b=1, d=1, u=1)
    sign = lambda i, j: perm(i, j, parity)
    assert sign('tachg', 'tchga') == -1
    # two cylinders with translations t,u and reduced orientations c,d.
    assert sign('tcudhg', 'tuhgdc') == 1
    # incoming and outgoing, then at a path
    assert -sign('tcx', 'txc') == -1
    assert sign('xtc', 'tcx') == 1
    assert -sign('ztcx', 'tzxc') == 1
    assert sign('zxtc', 'tczx') == 1
    for k in (0, 1):
        # Test at the circle output after the round outgoing cylinder breaks.
        parity['a'] = k
        assert sign('acx', 'cax') == (-1)**k
        # After the Stokes sign on a single main piece:
        assert -sign('xtchg', 'tcxhg') * sign('acx', 'cax') == -(-1)**k
        # The new arm is on the outgoing side. Its test is on the cylinder.
        assert -sign('xtchg', 'tcxhg') == -1
    for k in range(1, 1000, 2):
        assert (-1)**k == -1 and k**12 > 0


def model():
    # Four basis vectors per charge: two even fixed lines followed by an odd/even
    # anti-sector pair. Odd and even filtration changes need not coincide.
    n = 4*4
    t = diag(*([1, 1, -1, -1]*4))
    eps = diag(*([1, 1, -1, 1]*4))
    d, h, v = zeros(n), zeros(n), eye(n)
    for l in range(4):
        a = 4*l
        d[a+3, a+2] = h[a+2, a+3] = 1
        if l < 3:
            for j in range(4):
                v[a+j+4, a+j] = (l+1)*(j+1)
    D = v*d*v.inv()
    B = d-D
    assert D**2 == zeros(n) and d*B+B*d == B**2
    assert B != zeros(n) and B*t == t*B and B*eps == -eps*B
    assert all(not B[i, j] or i//4 > j//4 for i in range(n) for j in range(n))
    minus = (eye(n)-t)/2
    error = D*h+h*D-minus
    assert error**4 == zeros(n)
    H = h*sum(((-error)**i for i in range(4)), zeros(n))
    assert D*H+H*D == minus
    b = v*(eye(n)[:, 0]+eye(n)[:, 3])
    assert D*b == zeros(n, 1) and b != t*b
    eta = H*(b-t*b)
    assert D*eta == b-t*b and eps*eta == -eta

    # Round input W, output H_boundary tensor W. The two round terms
    # act on opposite sides of rectangular graded matrices F(a).
    w = zeros(4)
    w[1, 0] = w[3, 2] = 1
    r = eye(4)
    r[2, 0], r[3, 1] = 2, 5
    delta = r*w*r.inv()
    R = tensor(v, r)
    d0 = tensor(d, eye(4))+tensor(eps, w)
    A = tensor(D, eye(4))+tensor(eps, delta)
    assert R*d0 == A*R
    left, right = d0-A, w-delta
    assert left != zeros(4*n) and d0*left+left*d0 == left**2
    assert right != zeros(4)
    F = lambda x: tensor(x, eye(4))
    def cov(x, s):
        return d0*x-s*x*w-left*x+s*x*right
    for j in range(n):
        x = eye(n)[:, j]
        assert cov(F(x), eps[j, j]) == F(D*x)
        assert F(x)*right != zeros(4*n, 4)
    assert cov(F(b), 1) == zeros(4*n, 4)
    assert cov(F(eta), -1) == F(b)-F(t*b)
    y = R.inv()*F(eta)*r
    assert d0*y+y*w == R.inv()*(F(b)-F(t*b))*r
    return n


if __name__ == "__main__":
    faces()
    print("Orientation and odd meridian checks passed. Filtered boundary dimension", model())
