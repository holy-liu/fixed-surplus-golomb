"""Independent checks of the finite matrix identities in FourthRoot.pdf.

Only the conversion between coefficients and Fourier groups uses
floating point. The matching and finite interval checks use integers.
"""
from fractions import Fraction as F
from itertools import product
from cmath import exp, pi
from random import Random


def matprod(a, b):
    cols = list(zip(*b))
    return [[sum(v*w for v, w in zip(r, c)) for c in cols] for r in a]


def matches(items):
    if not items:
        yield []
    else:
        for j in range(1, len(items)):
            for rest in matches(items[1:j]+items[j+1:]):
                yield [(items[0], items[j])]+rest


def centered(n, ell):
    # Integer matrix ell times the projection.
    return [[ell*(i == j)-(i//ell == j//ell) for j in range(n)] for i in range(n)]


def check_pairs(ell):
    n = 2*ell
    q = [[(i+j+1)**2 if i//ell != j//ell else 0 for j in range(n)] for i in range(n)]
    p = centered(n, ell)
    target = matprod(p, matprod(q, p))
    first = [[0]*n for _ in range(n)]
    second = [[0]*n for _ in range(n)]
    count = 0
    for a, b in product(matches(list(range(ell))), matches(list(range(ell, n)))):
        m = [[0]*n for _ in range(n)]
        for i, j in a+b:
            m[i][j] = m[j][i] = -1
            m[i][i] = m[j][j] = 1
        z = matprod(m, matprod(q, m))
        count += 1
        for i in range(n):
            for j in range(n):
                first[i][j] += m[i][j]
                second[i][j] += z[i][j]
    for i in range(n):
        for j in range(n):
            assert (ell-1)*first[i][j] == p[i][j]*count
            assert (ell-1)**2*second[i][j] == target[i][j]*count
    return count


def entry(f, i, j, e):
    # Multiply an entry of the compressed Laurent matrix by e**2.
    first, last = i//e*e, j//e*e
    return sum(((a == i)*e-1)*((b == j)*e-1)*f.get(a-b, 0)
               for a in range(first, first+e) for b in range(last, last+e))


def response(f, e):
    b = max(map(abs, f))+2*e
    return {d: F(sum(entry(f, i, i-d, e) for i in range(e)), e**3)
            for d in range(-b, b+1)}


def test(ell, rng):
    cap = 2*ell
    f = {i: rng.randrange(-20, 21) for i in range(-cap, cap+1)}
    rf = response(f, ell)
    # Check both orientations, using a nonsymmetric test.
    assert sum(v*rf[i] for i, v in f.items()) == F(sum(
        entry(f, i, i-d, ell)**2 for d in rf for i in range(ell)), ell**5)
    n = 9*ell
    a = [[f.get(i-j, 0) for j in range(n)] for i in range(n)]
    p = centered(n, ell)
    h = matprod(p, matprod(a, p))
    for d in rf:
        v = [h[i][i-d] for i in range(n) if 0 <= i-d < n]
        assert all(v[b] == v[b-ell] for b in range(ell, len(v)))
        assert abs(F(sum(v), ell**2)-(n-abs(d))*rf[d]) <= 8*ell*max(map(abs, f.values()))
    for t in (0, 0.001, 0.1, -0.22, 0.49, -0.5):
        angles = [2*pi*(a+t)/ell for a in range(ell)]
        prob = [abs(sum(exp(-1j*theta*j) for j in range(ell))/ell)**2 for theta in angles]
        old = [sum(v*exp(-1j*d*theta) for d, v in f.items()) for theta in angles]
        direct = [sum(float(v)*exp(-1j*d*theta) for d, v in rf.items()) for theta in angles]
        q = sum(a*b for a, b in zip(prob, old))
        output = [(1-2*p)*z+p*q for z, p in zip(old, prob)]
        assert max(abs(x-y) for x, y in zip(direct, output)) < 1e-9
    return len(rf)


if __name__ == '__main__':
    print('Matching configurations checked exactly', sum(check_pairs(e) for e in (2, 4, 6)))
    rng = Random(97231)
    cases = [test(e, rng) for e in (4, 5, 6, 8, 10, 12)]
    print('Exact finite boundary identities', sum(cases))
    print('Fourier groups compared to projected matrices', 6*len(cases))
