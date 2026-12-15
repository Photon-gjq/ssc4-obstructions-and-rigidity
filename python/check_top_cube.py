"""Exact cubical and step conventions of Note 114 (finite controls only)."""
from fractions import Fraction as F


def face(r):
    # Product cells with boundary oriented by outward normal first.
    def bd(cell):
        for i,entry in enumerate(cell):
            if isinstance(entry,tuple):
                for j,t in enumerate(entry):
                    yield cell[:i]+(t,)+cell[i+1:], (-1)**(sum(isinstance(x,tuple)
                                                        for x in cell[:i])+1-j)
    for n in range(1,29):
        row={}
        for i in range(n):
            for c,s in bd(((i,i+1),)+((0,1),)*(r-1)):
                row[c]=row.get(c,0)+s
        assert all(not k or not isinstance(c[0],int) or c[0] in (0,n)
                   for c,k in row.items())
        assert row[(n,)+((0,1),)*(r-1)]==1
        assert row[(0,)+((0,1),)*(r-1)]==-1
        bd2={}
        for c,k in row.items():
            for u,t in bd(c):
                bd2[u]=bd2.get(u,0)+k*t
        assert not any(bd2.values())
    return 28


def step(x):
    return x+min(1,max(0,x/2))


def stepinv(x):
    return x if x<=0 else (x-1 if x>=3 else 2*x/3)


def deform(x,period,inv=False):
    # increasing PL map of period P, f(0)=0, f(1/2)=3/4, f(1)=1
    z=x//period
    t=x-z*period
    if inv:
        v=2*t/3 if t<=F(3,4) else (2*t-1 if t<=1 else t)
    else:
        v=3*t/2 if t<=F(1,2) else ((1+t)/2 if t<=1 else t)
    return v+z*period


def test(p):
    n=0
    for x in (F(k,24) for k in range(-144,24*(p+5))):
        assert stepinv(step(x))==x
        for period in (p,1):
            y=deform(x,period,True)
            assert deform(y,period)==x
            top=deform(y-1,period)+1
            cut=step(deform(stepinv(y),period))
            if x<0:
                assert cut==x
            if x>5:
                assert cut==top
            if period==1:
                assert top==x
                assert cut==x or 0<=x<=5
            n+=1
    assert any(step(deform(stepinv(deform(F(k,24),1,True)),1))!=F(k,24)
               for k in range(1,120))
    return n


def rotations():
    # The top discrepancy (A P)(P A)^-1, compared as permutations.
    from itertools import permutations
    def compose(a,b):
        return tuple(a[i] for i in b)
    def inv(a):
        return tuple(a.index(i) for i in range(len(a)))
    n=0
    for m in (2,3,5,7):
        A=tuple(range(1,m))+(0,)
        for P in permutations(range(m)):
            AP=compose(A,P)
            PA=compose(P,A)
            diff=compose(AP,inv(PA))
            comm=compose(A,compose(P,compose(inv(A),inv(P))))
            assert diff==comm
            assert (diff==tuple(range(m)))==(AP==PA)
            n+=1
    return n


if __name__=="__main__":
    print("cubical boundaries:",sum(face(r) for r in (2,3,4)))
    print("step evaluations:",sum(test(p) for p in (2,3,5,7,11,13,17,19,23,29,31)))
    print("top face permutations:",rotations())
