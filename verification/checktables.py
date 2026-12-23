"""Exhaustive cross-checks of two individual examples. Run with python3 checktables.py."""
from itertools import product
from collections import Counter
from fractions import Fraction


def check(name, carrier, mul, identity, test=None):
    n = len(carrier)
    index = {x: i for i, x in enumerate(carrier)}
    E = index[identity]
    values = range(n)
    m = [[index[mul(x, y)] for y in carrier] for x in carrier]
    for x in values:
        assert m[x][E] == m[E][x] == x
        assert len(set(m[x])) == n and len({m[y][x] for y in values}) == n
    hist = Counter()
    nucleus = set(values)
    for x, y in product(values, repeat=2):
        size = 0
        for z in values:
            assert m[m[x][y]][m[z][x]] == m[m[x][m[y][z]]][x]
            ok = m[m[x][y]][z] == m[x][m[y][z]]
            if test:
                assert ok == test(carrier[x], carrier[y], carrier[z])
            size += ok
            if not ok:
                nucleus.difference_update((x, y, z))
        hist[size] += 1
    good = sum(k * v for k, v in hist.items())
    print(name, 'order', n, 'nucleus size', len(nucleus), 'associating triples', good,
          'of', n**3, 'probability', Fraction(good, n**3))
    print('  |S_xy| -> pair count', dict(sorted(hist.items())))
    return good, len(nucleus), max(k for k in hist if k < n)


def dihedral(p, q):
    # As in DihedralGroup 4, (a,b) represents s^b r^a.
    a, b = p
    c, d = q
    return ((c - a if d else a + c) % 4, b ^ d)


def inv(p):
    a, b = p
    return (a if b else -a % 4, b)


def chein(x, y):
    p, i = x
    q, j = y
    if i:
        return (dihedral(inv(q), p), 0) if j else (dihedral(p, inv(q)), 1)
    return (dihedral(q, p), 1) if j else (dihedral(p, q), 0)


def proj(x):
    (a, b), i = x
    return a % 2, b, i


def dot(u, v):
    return sum(a * b for a, b in zip(u, v)) % 2


def cross(u, v):
    return tuple((u[i-2] * v[i-1] - u[i-1] * v[i-2]) % 2 for i in range(3))


def singular(x, y, z):
    return dot(proj(x), cross(proj(y), proj(z))) == 0


def zorn(x, y):
    a, b, u, v = x
    c, d, w, t = y
    return ((a*c + dot(u, t)) % 2, (b*d + dot(v, w)) % 2,
            tuple((a*r + d*s - k) % 2 for r, s, k in zip(w, u, cross(v, t))),
            tuple((c*r + b*s + k) % 2 for r, s, k in zip(v, t, cross(u, w))))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O so that assertions are checked.')
    bits = range(2)
    D = list(product(range(4), bits))
    C = list(product(D, bits))
    assert check('Chein M(D8,2)', C, chein, ((0, 0), 0), singular) == (2752, 2, 8)
    vectors = list(product(bits, repeat=3))
    M = [(a, b, u, v) for a, b, u, v in product(bits, bits, vectors, vectors)
         if (a*b - dot(u, v)) % 2 == 1]
    zero = (0, 0, 0)
    assert check('Paige M(2)', M, zorn, (1, 1, zero, zero)) == (179712, 1, 24)
