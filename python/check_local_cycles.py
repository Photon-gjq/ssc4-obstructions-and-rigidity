"""Finite checks for Notes 73 and 74. Discrete signs, arbitrary torsion, budgets."""
from itertools import product
from fractions import Fraction as F
from random import Random

rng = Random(7334)


def model(m, modulus):
    # Outgoing labels on a periodic grid. Extra plaquettes can be arbitrarily
    # complex, including components which have zero integral winding.
    vertices = list(product(range(m), repeat=4))

    def plus(v, i):
        x = list(v)
        x[i] = (x[i]+1) % m
        return tuple(x)

    edges = [(v,i) for v in vertices for i in range(4)]
    flow = dict.fromkeys(edges,0)
    for v in vertices:
        if v[1:] == (0,0,0):
            flow[v,0] = 1
    for _ in range(4*m**4):
        v = rng.choice(vertices)
        i,j = rng.sample(range(4),2)
        w = rng.randrange(-11,12)
        flow[v,i] += w
        flow[plus(v,i),j] += w
        flow[plus(v,j),i] -= w
        flow[v,j] -= w
    # Total outward sum zero and global flux on every coordinate seam.
    div = dict.fromkeys(vertices,0)
    for (v,i), f in flow.items():
        div[v] += f
        div[plus(v,i)] -= f
    assert not any(div.values())
    for i in range(4):
        for t in range(m):
            assert sum(flow[v,i] for v in vertices if v[i]==t)==int(not i)

    # A real-height wall in a patch can give different signs on the two
    # centers. Each shared face has an arbitrary negative part plus its
    # complement. The latter can be nonzero even for a zero total.
    neg = {v: rng.randrange(2) for v in vertices}
    cut = {e: rng.randrange(-16,17) for e in edges}
    local = dict.fromkeys(vertices,0)
    corrected = dict.fromkeys(vertices,0)
    crossing = {}
    for e in edges:
        v,i = e
        u = plus(v,i)
        f = flow[e]
        c = cut[e]
        local[v] -= c
        local[u] += c
        corrected[v] -= c - neg[v]*f
        corrected[u] += c - neg[u]*f
        crossing[e] = (neg[v]-neg[u])*f
    assert local == corrected
    assert sum(corrected.values()) == sum(crossing.values()) == 0
    # Local region uses only cells tagged 'inside'. Boundary terms exactly
    # account for every possible discrepancy at the rim.
    patch = {v: rng.randrange(2) for v in vertices}
    lhs = sum(patch[v]*local[v] for v in vertices)
    inside = rim = 0
    for (v,i), f in flow.items():
        u = plus(v,i)
        if patch[v] and patch[u]:
            inside += crossing[v,i]
        if patch[v] != patch[u]:
            rim += (patch[u]-patch[v])*cut[v,i]
            rim += (patch[v]*neg[v]-patch[u]*neg[u])*f
    assert lhs == inside+rim
    assert (lhs-inside-rim) % modulus == 0
    # Crossing a global angular wall uses a lift over each edge, with a
    # winding correction when passing a periodic seam.
    shift = {v: rng.randrange(-3,4) for v in vertices}
    total = sum((int(i == 0 and v[i]+1==m) + shift[v]-shift[plus(v,i)]) * f
                for (v,i), f in flow.items())
    assert total % modulus == 1
    return len(edges)


def selection_checks():
    # Exact finite prefixes of the error and tail weights.
    for n in range(1,21):
        hs = [F(1,4**j) for j in range(1,n+1)]
        assert sum(2**j*h for j,h in enumerate(hs,1)) < 1
        assert sum(F(2**m,2**(3*m)) for m in range(1,n+1)) < F(1,3)
        lengths = [F(rng.randrange(1,320),2**12) for _ in range(107)]
        for t in range(1,8):
            eta = F(1,2**t)
            assert sum(w*w for w in lengths if w<=eta) <= eta*sum(lengths)
            assert sum(int(w>eta) for w in lengths) <= sum(lengths)/eta


if __name__ == "__main__":
    count = sum(model(m,p) for m,p in product(range(3,8),[2,3,4,5,7,9,11]))
    selection_checks()
    print("PASS: integral and torsion incidence checks on", count,
          "edges. Error and tail estimates passed.")
