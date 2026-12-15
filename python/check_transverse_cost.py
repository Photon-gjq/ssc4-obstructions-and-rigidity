"""Exact interval, congruence and interpolation checks for Notes 75-76."""
from fractions import Fraction as F
from random import Random


def rates():
    # D=m^a, beta <= C_R m^(1-a), upper energy m^t.
    a, t = F(2,5), F(9,10)
    bad = max(t-3, -12*a+4*t)
    assert a/4+t == 1 and a+3*(1-a)+bad == 1
    # General marking, alpha=delta/m, beta=O_R(1).
    t = F(3,7)
    bad = max(t-3,-12+4*t)
    assert bad == t-3
    # Interpolate d^{-b} on B with d^{-2} controlled by M^4.
    def inv_exp(b):
        return 2*b*t + (1-b/2)*bad
    rhs = [F(1,2)+t,
           F(1,2)+2*t/3+inv_exp(F(3,2))/3,
           F(3,4)+t/3+2*inv_exp(F(3,8))/3,
           1+bad]
    assert max(rhs) == rhs[1] == 1
    assert rhs[1]-1 == F(7,4)*t-F(3,4)
    assert rhs[2]-1 == F(11,8)*t-F(15,8)
    assert rhs[3]-1 == t-3
    return rhs


def geometry():
    count = 0
    for j in range(1,100):
        v = F(j,100)
        for b in range(1,10):
            eta = min(v,1-v)*b/12
            a = (min(v,1-v)-eta)/4
            left = (-v+eta+a,-a)
            right = (a,1-v-eta-a)
            for lo,hi in (left,right):
                assert lo < hi
                assert lo+v-eta >= a and hi+v+eta <= 1-a
            assert min(left[1]-left[0],right[1]-right[0]) == min(v,1-v)-eta-2*a
            count += 1
    rng = Random(76)
    for p in [2,3,5,7,11,13]:
        for m in range(p,500,p):
            e = (1,0,0,0)
            z = tuple(rng.randrange(-3,4) for _ in range(4))
            A1 = tuple(c+m*b for c,b in zip(e,z))
            assert all((a-c)%m == 0 for a,c in zip(A1,e))
            assert (A1 == e) == (z == (0,0,0,0))
            assert tuple(m*(F(c,m)+b) for c,b in zip(e,z)) == A1
            assert m%p == 0 and sum(i%p==0 for i in range(m)) == m//p
    return count


if __name__ == "__main__":
    print("PASS:", geometry(), "intervals; powers on general RHS:", rates())
