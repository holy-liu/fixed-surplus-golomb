"""Integer certificates for the effective lower bound. Python 3, standard library.
Run in the repository root using python verify_effective.py.
"""
from fractions import Fraction as F
from math import comb
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parent
DATA = json.loads((ROOT / 'effective.json').read_text())
Q = DATA['Q']
U = F(3099028818, 10**9)
G = F(1311, 10000)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def floor_value(b, u=U, g=G):
    # Largest integer n with n <= 4*b - u*sqrt(b) + g/sqrt(b).
    assert b > 0 and 0 < u*b-g
    a = u*b - g
    def ok(n):
        return n <= 4*b and (4*b-n)**2*b*a.denominator**2 >= a.numerator**2
    lo, hi = 0, 4*b+1
    while hi > lo+1:
        m = (hi+lo)//2
        if ok(m):
            lo = m
        else:
            hi = m
    assert ok(lo) and not ok(lo+1)
    return lo


def short_tests():
    lean = (ROOT / 'SiteCases.lean').read_text(encoding='utf-8')
    seen = set()
    for row in DATA['short']:
        b, n, w, p = (row[k] for k in ('b', 'N', 'w', 'p'))
        assert n == floor_value(b) and b not in seen
        assert n+len(w)-1 <= len(p) and sum(w) == Q
        assert all(dot(w, w[i:]) >= 0 for i in range(len(w)))
        cost = ((len(p)-4*b)*Q**2 + 4*b*dot(w, w) + dot(p, p) - 2*Q*sum(p)
                + 4*sum(max(0, dot(w, p[i:])) for i in range(n)))
        assert cost < 0
        for letter, a in [('w', w), ('p', p)]:
            start = f'def {letter}{b} : List ℤ := ['
            text = lean.split(start)[1].split(']')[0]
            assert list(map(int, re.findall(r'-?\d+', text))) == a
        theorem = f'theorem bound{b} : {n-1} < Exact.diameter {b} :='
        assert theorem in lean
        assert f'lower (Q := {Q}) (v := w{b}) (z := p{b}) (by decide +kernel)' in lean
        print(f'b={b:2d}  N={n:3d}  integer cost {cost}')
        seen.add(b)
    assert seen == set(range(2,21)) | {46}
    return seen


# Values in ordinary powers of u on [0,1]. The input is Q times a row.
# On a cell, the numerator is 2*Q*p(j+u).
def cells(v, left):
    a = b = left
    for c in v+[0,0]:
        yield (a+b, 2*(b-a), a-2*b+c)
        a, b = b, c


def int_square(v, left=0, linear=False):
    # Result is 120*Q^2 times the integral of v^2 or v^2-2*v.
    # Subtracting the linear term uses 120 times integer coefficients.
    acc = 0
    for a, b, c in cells(v, left):
        acc += 30*a*a + 30*a*b + 10*(b*b+2*a*c) + 15*b*c + 6*c*c
        if linear:
            acc -= Q*(120*a + 60*b + 40*c)
    return acc


def spline_controls():
    # Degree-five Bernstein coefficients of 120*B6(l+u) on [0,1].
    # For (x+u)^5 the i-th coefficient is x^(5-i)*(x+1)^i.
    return [[sum((-1)**r * comb(6,r) * (l-r)**(5-i) * (l+1-r)**i
                 for r in range(l+1)) for i in range(6)] for l in range(6)]


MATRIX = spline_controls()


def products(w, v, left):
    # Shifts start at -2 for the two padded samples of v.
    n = len(w)
    u = [left, left] + v
    return [sum(w[i]*u[i+j] for i in range(min(n,len(u)-j))) for j in range(len(u))]


def pieces(b):
    # Each list gives the six coefficients of the numerator on one cell.
    # The denominator is 120*Q^2.
    # The final coefficient reaches two more cells beyond the list of samples.
    for j in range(len(b)):
        yield [sum(b[j+5-l]*MATRIX[l][i] for l in range(6) if j+5-l < len(b))
               for i in range(6)]


DEPTH = 10
DEN = 6*64**DEPTH
BASE = 120*Q*Q


def above(row, remaining=DEPTH):
    # DEN times an upper bound on the integral of the positive part.
    if max(row) <= 0:
        return 0
    if min(row) >= 0:
        return sum(row)*64**remaining
    if remaining == 0:
        return sum(max(x,0) for x in row)
    # Coefficients on each half in Bernstein form, multiplied by 32.
    # De Casteljau at the midpoint introduces the other factor two.
    l = [(2**(5-i))*sum(comb(i,t)*row[t] for t in range(i+1)) for i in range(6)]
    r = [(2**i)*sum(comb(5-i,t)*row[i+t] for t in range(6-i)) for i in range(6)]
    return above(l, remaining-1)+above(r, remaining-1)


def contribution(w, p):
    polys = list(pieces(products(w, p, Q)))
    assert len(polys) == len(p) + 2
    pos = sum(above(row) for row in polys)
    return F(int_square(p, Q, True), BASE) + F(4*pos, DEN*BASE)


def long_test(row, B, u, g):
    w, p, q = (row[k] for k in ('w', 'p', 'q'))
    m = F(row['m'], 10000)
    assert m>0 and sum(w) == Q
    corr = products(w,w,0)
    assert min(corr) >= 0
    K = list(pieces(corr))
    J = F(int_square(w), BASE)
    assert J > 0 and K[0][0] == J*BASE
    H = len(w)+2 + contribution(w,p) + contribution(w[::-1],q)
    assert 2*(m*J+H/m) < u
    assert 4*B >= (2 + F(len(p)+len(q)-len(w)+2)/m)**2
    # Coefficients of (j+u)^2 in the degree-five basis.
    last = 0
    for j, poly in enumerate(K):
        if 4*B*j*j >= m*m:
            break
        last = j+1
        for i, y in enumerate(poly):
            sq = j*j + F(2*j*i,5) + F(i*(i-1),20)
            assert m**3 * (J-F(y,BASE)) >= 12*g*sq
    assert 4*B*last*last >= m*m
    print(f'b>={B}  lengths {len(w)} {len(p)} {len(q)}  m={m}')
    print('  coefficient <', u, '  correction >=', g, '  curvature cells', last)
    print('  120 Q^2 J =', J*BASE)
    print('  120 Q^2 DEN H =', H*BASE*DEN)


def main():
    assert Q == 10**13
    # Correlating two single translates of B3 gives B6 centered at zero.
    # Its positive half occupies three cells of total mass 1/2.
    pulse = list(pieces(products([Q], [Q], 0)))
    assert len(pulse) == 3 and pulse[-1][0] > 0
    assert 2*sum(above(a) for a in pulse) == BASE*DEN
    print("The terminal two cells pass the single-pulse integral check.")
    assert floor_value(1) == 1
    short = short_tests()
    medium = (F(3099226,10**6), F(128,1000))
    a, b = DATA['long']
    long_test(a, 21, *medium)
    long_test(b, 240, U, G)
    exceptions = [t for t in range(21,240)
                  if floor_value(t,*medium) < floor_value(t)]
    assert set(exceptions).issubset(short)
    assert exceptions == [46]
    print('Extra short test at', exceptions)
    from starting import lower, minimum
    for t in list(range(1,5000)) + [10**100, 10**1000+7]:
        assert lower(t) == floor_value(t)
    for b, d in enumerate([1,3,6,9], 1):
        span, g, marks = minimum(b)
        assert span == d and len(marks)==b+g and g>0 and min(marks)==0 and max(marks)==d
        assert all(sum(j+i in marks for j in marks) <= g for i in range(1,d+1))
    print('Starting point checked through 4999 and on two large integers.')
    print('All integer checks passed.')


if __name__ == '__main__':
    main()
