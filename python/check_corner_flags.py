"""Exact finite incidence and charge checks for Note 70. No analytic claims."""
from collections import Counter
from itertools import permutations, product
from math import factorial


def sgn(p):
    return (-1)**sum(a > b for i, a in enumerate(p) for b in p[i+1:])


def check_flags(k):
    # A normalized corner with all k edges distinguished, canonical normal order.
    # Test both the unrestricted prism and the truncation by retained vacuum.
    for vac in (False, True):
        counts = Counter()
        first = Counter()
        last = Counter()
        for order in permutations(range(k)):
            sign = sgn(order)
            verts = tuple(frozenset(order[:i]) for i in range(k+1))
            # shorter flags reaching this corner by one geometric boundary
            counts[verts[:-1]] += (-1)**(k-1)*sign
            if vac:
                last[verts[:-1]] += (-1)**(k-1)*sign
                continue
            for i in range(k+1):
                face = verts[:i]+verts[i+1:]
                counts[face] += (-1)**i*sign
            # independent product sign from fixing first d then the smaller flag
            d = order[0]
            rest = sgn(order[1:])
            assert sign == (-1)**d * rest
            first[verts[1:]] += (-1)**d * rest
            # outgoing odd cylinder crosses remaining normals, then simplex
            assert sgn(tuple(range(1,k)) + (0,)) * (-1)**(k-1) == 1
        counts.subtract(first)
        counts.subtract(last)
        assert not any(counts.values())
        assert len(last if vac else first) == factorial(k)


def check_tree(parent, through, charged):
    # i>0 labels its incident edge toward the root. 'through' consists of
    # the nodes of either or both chains. Every other edge is a point edge.
    n = len(parent)
    active = []
    for mask in range(1 << (n-1)):
        retained = [0]
        marks = 0
        for i in range(1, n):
            if parent[i] in retained:
                if mask & (1 << (i-1)):
                    marks += int(i not in through)
                else:
                    retained.append(i)
        active.append((frozenset(retained), sum(i in charged for i in retained),
                       marks))
    transitions = 0
    for mask, (nodes, q, m) in enumerate(active):
        for i in range(1, n):
            bit = 1 << (i-1)
            if bit & mask:
                continue
            nxt, q1, m1 = active[mask | bit]
            if i in nodes:
                assert nxt < nodes and (q1, m1) < (q, m)
            else:
                assert (nxt, q1, m1) == (nodes, q, m)
            if q == 0:
                assert q1 == 0
            transitions += 1
    return transitions


def tree_models(n):
    # Chains numbered first, then arbitrary recursively labeled point vertices.
    for a in range(n):
        for b in range(n-a):
            through = set(range(1, a+b+1))
            base = [-1] + list(range(a))
            if b:
                base += [0] + list(range(a+1, a+b))
            for rest in product(*(range(i) for i in range(a+b+1, n))):
                parent = base + list(rest)
                possible = [0]
                for i in range(1,n):
                    sites = sum(parent[j] == i for j in range(a+b+1,n))
                    if sites >= (1 if i in through else 2):
                        possible.append(i)
                for ghost_mask in range(1 << len(possible)):
                    ghosts = {i for j, i in enumerate(possible)
                              if ghost_mask & (1 << j)}
                    yield parent, through, set(range(n))-ghosts


def check_scalars():
    # A one-coordinate model that retains order among contributors.
    # A homotopy sphere has transport 1 and arbitrary lower decorated terms.
    # A background can have arbitrary positive bare coefficients.
    for k in range(1,6):
        for z in product(range(-2,3), repeat=k):
            for bg in range(-2,3):
                def response(term, q):
                    return (term+q)**2 - 2*q
                def evaluate(labels):
                    # all bare positions except background are delta at 0
                    value = bg
                    for term in labels:
                        for q in range(6):
                            value += (1 if q == 0 else bg**q) * response(term,q)
                    return value
                assert evaluate(z) == bg + sum(evaluate([t])-bg for t in z)
                if bg == 0:
                    assert evaluate(z) == sum(t*t for t in z)


if __name__ == "__main__":
    for k in range(1,8):
        check_flags(k)
    cases = steps = 0
    for n in range(1,7):
        for model in tree_models(n):
            steps += check_tree(*model)
            cases += 1
    check_scalars()
    print("PASS: flags through 7 edges,", cases, "trees,", steps,
          "cut transitions and affine response identities")
