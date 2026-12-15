"""Exact finite checks for Note 115. Python 3.9+, standard library."""
from itertools import product, combinations_with_replacement


def rank_mod(rows, p):
    a = [list(z) for z in rows]
    row = 0
    for j in range(len(a[0])):
        i = next((i for i in range(row, len(a)) if a[i][j] % p), None)
        if i is None:
            continue
        a[row], a[i] = a[i], a[row]
        inv = pow(a[row][j], -1, p)
        a[row] = [(x * inv) % p for x in a[row]]
        for i in range(row+1, len(a)):
            a[i] = [(x-a[i][j]*y) % p for x, y in zip(a[i], a[row])]
        row += 1
    return row


def homology(p):
    E = list(product(range(p), repeat=3))
    ij = list(combinations_with_replacement(range(3), 2))
    cyclic = [[w[i]*w[j] % p for i, j in ij] +
              [w[0]*w[1]*w[2] if p == 2 else 0] for w in E[1:]]
    t = [0]*6+[1]
    assert rank_mod(cyclic, p) == 6 + (p == 2)
    assert rank_mod(cyclic+[t], p) == 7
    if p == 2:
        assert [sum(column) % 2 for column in zip(*cyclic)] == t
    return len(cyclic)


def placement(p):
    E = list(product(range(p), repeat=3))
    n = p*(p-1)//2
    # All planes via normalized nonzero covectors.
    planes = [a for a in E[1:] if next(x for x in a if x) == 1]
    covers = sums = 0
    for a in planes:
        H = [x for x in E if sum(t*z for t, z in zip(x, a)) % p == 0]
        assert len(H) == p*p
        for b in E:
            if not sum(t*z for t, z in zip(b, a)) % p:
                continue
            total = [sum(x[i] for x in H) + p*n*b[i] for i in range(3)]
            assert all(x % p == 0 for x in total)
            covers += 1
            if p > 2:
                for s in H[1:]:
                    assert all(n*(s[i]+b[i]) % p == 0 for i in range(3))
                    sums += 1
    return covers, sums


def binary_parity():
    E = list(product(range(2), repeat=3))
    count = 0
    for a in product(E[1:], repeat=3):
        if rank_mod(a, 2) != 3:
            continue
        perm = [tuple(sum(r*t for r, t in zip(x, v))%2 for v in a) for x in E]
        assert sorted(perm) == E
        assert sum(x > y for i, x in enumerate(perm) for y in perm[i+1:])%2 == 0
        count += 1
    assert count == 168
    return count


if __name__ == "__main__":
    print("even binary bases", binary_parity())
    for p in (2, 3, 5, 7):
        print(p, "cyclic tests", homology(p), "charts and odd quotient sums", placement(p))
    for p in (11, 13, 17, 19):
        print(p, "cyclic tests", homology(p))
