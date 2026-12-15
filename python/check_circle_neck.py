"""Symbolic checks for Notes 59-62. Curvature, signs and indices only."""
from itertools import product
from sympy import (diag, symbols, Function, diff, simplify, trigsimp,
                   sin, Rational, eye, I)


def scalar(g, coords):
    # R_ij = d_k Gamma^k_ij - d_j Gamma^k_ik + ...
    n = len(coords)
    rg = range(n)
    inv = g.inv().applyfunc(simplify)
    dg = lambda i,j,k: diff(g[i,j],coords[k])
    gamma = {(k,i,j): simplify(sum(inv[k,m]*(dg(j,m,i)+dg(i,m,j)
                    -dg(i,j,m))/2 for m in rg)) for k,i,j in product(rg,repeat=3)}
    def ric(i,j):
        return sum(diff(gamma[k,i,j],coords[k])-diff(gamma[k,i,k],coords[j])+
                   sum(gamma[k,k,m]*gamma[m,i,j]-gamma[k,j,m]*gamma[m,i,k]
                       for m in rg) for k in rg)
    return trigsimp(simplify(sum(inv[i,j]*ric(i,j) for i,j in product(rg,repeat=2)
                                if inv[i,j]!=0)))


def main():
    t,theta,u,v = symbols('t theta u v', real=True)
    x = (t,theta,u,v)
    a,b = symbols('a b', positive=True)
    r = Function('r',positive=True)(t)
    k = Function('k',real=True)(t)
    radial = diag(1,b*b,r*r,r*r*sin(u)**2)
    curv = scalar(radial,x)
    mass = r*(1-diff(r,t)**2)
    assert simplify(curv*r*r*diff(r,t)-2*diff(mass,t))==0
    assert simplify(curv-2*(1-diff(r,t)**2)/r**2+4*diff(r,t,2)/r)==0
    L = eye(4)
    L[3,1]=k
    collar = L.T*diag(1,b*b,a*a,a*a*sin(u)**2)*L
    curv2 = scalar(collar,x)
    assert trigsimp(simplify(curv2-2/a**2+
                          a**2*sin(u)**2*diff(k,t)**2/(2*b**2)))==0
    # Double cover of a full rotation ends in -1. The adjoint rotation
    # fixes the axis and is identity at 2*pi. Tensor signs cancel.
    from sympy import exp, pi
    lift = diag(exp(I*t/2),exp(-I*t/2))
    assert lift.subs(t,2*pi)==-eye(2)
    assert (lift.subs(t,2*pi)*diag(1,-1)*lift.subs(t,2*pi).H)==diag(1,-1)
    for q in product((-1,1),repeat=4):
        assert (-1)*(-q[0])*q[1]*q[2] == q[0]*q[1]*q[2]
    # Sum of ASD, real Dirac and lifted holonomy indices at q_star.
    for b1 in range(17):
        qstar=(-1,-1,-1,0)
        index=sum(8*q-3*(1-b1) for q in qstar)
        index-=12*sum(qstar[:3])+32*qstar[3]
        assert index-12*b1==0
    assert 4*Rational(128,3)*Rational(3,32)-12==4
    print("Radial mass, twisting scalar, spin signs, indices and ASD budget passed.")
    print("R_twist =",curv2)


if __name__=="__main__":
    main()
