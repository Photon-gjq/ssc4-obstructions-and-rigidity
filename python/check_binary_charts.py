"""Binary grid, chart changes and integral finite differences in Note 113."""
from itertools import product, permutations
from random import Random

E=set(range(1,8))
planes=[{v for v in E if bin(v & k).count("1")%2==0} for k in range(1,8)]
pairs=[(0,1),(0,2),(1,2)]
def bits(v):
    return [(v>>i)&1 for i in range(3)]

def wedge(a,b):
    x,y=bits(a),bits(b)
    return sum(((x[i]*y[j]^x[j]*y[i])<<k) for k,(i,j) in enumerate(pairs))

def read(A,v):
    return sum(x*y for x,y in zip(bits(A),bits(v)[::-1]))%2

def omega(H):
    a,b=sorted(H)[:2]
    return wedge(a,b)

def change(H,d,K,e,w):
    h=next(iter(H-{w}))
    k=next(iter(K-{w}))
    # Four sites represented in E/<w>. Work in doubled coordinates.
    def grid(A,B):
        a,b=bits(A),bits(B)
        return [[0,0,0],b,a,[i+j for i,j in zip(a,b)]]
    X,Y=grid(h,d),grid(k,e)
    dif=[sum(ys)-sum(xs) for xs,ys in zip(zip(*X),zip(*Y))]
    assert all(t%2==0 for t in dif)
    T=sum(((t//2)%2)<<i for i,t in enumerate(dif))
    assert T==h^d^k^e
    proj=lambda a:min(a,a^w)
    assert len({proj(a) for a in [0,h,d,h^d]})==4
    assert {proj(a) for a in [0,h,d,h^d]}=={proj(a) for a in [0,k,e,k^e]}
    assert wedge(w,T)==omega(H)^omega(K)^wedge(w,d)^wedge(w,e)
    assert read(wedge(w,T),w)==0

def finite_diff(F):
    return sum((-1)**(3-sum(bits(v)))*F(v) for v in E)

def main():
    n=0
    for H,K in permutations(planes,2):
        w,=H&K
        for d,e in product(E-H,E-K):
            change(H,d,K,e,w)
            n+=1
    # Every choice of complement, using arbitrary basis charts on the axes.
    # Compute each chart reading directly by adding overlap differences.
    count=0
    hypers={w:[i for i,H in enumerate(planes) if w in H] for w in E}
    def om(i,w,d):
        return omega(planes[i])^wedge(w,d)
    for ds in product(*(sorted(E-H) for H in planes)):
        def jump(i,j,v):
            return om(i,v,ds[i])^om(j,v,ds[j])
        basis={w:hypers[w][0] for w in (1,2,4)}
        q={}
        for v in (1,2,4,3,5,6,7):
            if v in basis:
                i=basis[v]
                qi=0
            else:
                a=v & (-v)
                b=v^a
                i,=set(hypers[a])&set(hypers[b])
                qi=q[a,i]^q[b,i]
            for j in hypers[v]:
                q[v,j]=qi^jump(i,j,v)
            assert len({read(q[v,j],v) for j in hypers[v]})==1
        assert finite_diff(lambda w:read(q[w,hypers[w][0]],w))%2==1
        count+=1
    # Changes of generator lifts add arbitrary integral quadratic terms.
    rng=Random(17)
    for _ in range(1000):
        coeff=[[rng.randrange(-1000,1000) for i in range(3)] for j in range(3)]
        def term(v):
            w=bits(v)
            return sum(w[i]*coeff[i][j]*w[j] for i,j in product(range(3),repeat=2))
        assert finite_diff(term)==0
    # Full lattice basis check over F_2, including all invertible triples.
    bases=0
    for a,b,c in product(E,repeat=3):
        v=read(wedge(a,b),c)^read(wedge(b,c),a)^read(wedge(c,a),b)
        independent=len({a,b,c,a^b,b^c,c^a,a^b^c,0})==8
        assert v==independent
        bases+=v
    print("ordered overlaps:",n,"charts:",count,"binary bases:",bases,
          "integral lift changes:",1000)

if __name__=="__main__":
    main()
