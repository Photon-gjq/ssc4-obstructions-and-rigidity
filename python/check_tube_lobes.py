"""Test the lift arithmetic and the local discriminant in Note 90."""
import sympy as sp


def test():
    pairs = 0
    for k in range(-60, 61):
        for n in range(1, 90):
            labels = [j for j in range(n) if (j+k) % n == 0]
            assert len(labels) == 1
            j, = labels
            # Each argument position hits exactly one opposite sheet.
            assert sorted((i+j) % n for i in range(n)) == list(range(n))
            first = (k+j)//n
            second = 1-first
            if n > abs(k)+1:
                assert {first, second} == {0, 1}
            pairs += 1
    s, u, v, w, r = sp.symbols("s u v w r")
    arc = sp.Matrix([s**2, s**3+u*s, v*s, w*s])
    diff = (arc - arc.subs(s, -s)).applyfunc(lambda p: sp.cancel(p / (2*s)))
    assert diff == sp.Matrix([0, s**2 + u, v, w])
    tangent = arc.diff(s).subs({u: -r**2, v: 0, w: 0})
    # Two argument derivatives and two normal derivatives span four-space.
    normal = arc.subs(s, r)-arc.subs(s, -r)
    jac = sp.Matrix.hstack(tangent.subs(s, r), -tangent.subs(s, -r),
                           normal.diff(v), normal.diff(w))
    assert sp.expand(jac.det()) == -32*r**5
    print(pairs, "sheet checks and the exact local Jacobian passed")


if __name__ == "__main__":
    test()
