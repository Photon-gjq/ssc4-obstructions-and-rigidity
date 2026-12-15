"""Index, boundary orientation dimensions and fixed-locus arithmetic in Note 126."""
from itertools import product
from sympy import Matrix, simplify, symbols


def w(v):
    return sum(v) + 5*v[3]


def idx(v):
    return -4*w(v)


def check_joins():
    q, v, u = symbols("q:4"), symbols("v:4"), symbols("u:4")
    x, b, c = idx(q)+12, idx(v), idx(u)+24
    assert simplify(x+b-24-idx(tuple(i+j for i, j in zip(q, v)))+12) == 0
    assert simplify(x+b+c-48-idx(tuple(i+j+k for i, j, k in zip(q, v, u)))+12) == 0
    assert simplify(c-1-12-12-idx(u)+1) == 0
    # A projected harmonic cut has k zero modes in each of the two degrees.
    k, d, h = symbols("k d h")
    assert simplify(8*d-k-h*d/2+2*k-((8-h/2)*d+k)) == 0
    # Eigenmodes in the scalar-exact pair give both graph choices.
    for sign in [-1, 1]:
        P = Matrix([[1, 1], [sign, -sign]])
        for mode in [Matrix([1, 0]), Matrix([0, 1])]:
            assert all(c != 0 for c in P.inv()*mode)


def fixed_bound():
    n, worst = 0, -100
    for abc in product(range(-9, 0), repeat=3):
        for last in range(-2, 6):
            q = abc + (last,)
            if w(q) > -3 or sum(q) >= 0 or last < 0:
                continue
            # At zero last charge the upper restriction on marks is obtained
            # by spending all available losses on marks of unit mass.
            for loss in range(13):
                d = sum(abc)-loss
                marks = loss+last
                assert d <= -3-marks
                for k, rank, par in product([9, 10], [0, 8], [0, 1]):
                    dim = (8-rank//2)*d+k+4*marks+par
                    assert dim < 0
                    worst = max(worst, dim)
                    n += 1
    assert worst == -1
    return n, worst


if __name__ == "__main__":
    check_joins()
    print("Join identities passed. Fixed-index cases and maximum", fixed_bound())
