"""Independent small checks of the projection iteration."""
from transforms import Solver
from cmath import exp, pi
from random import Random
from fractions import Fraction
from hashlib import sha256


def direct(a, n, direction=-1):
    return [sum(t*exp(direction*2j*pi*i*j/n) for j, t in enumerate(a))
            for i in range(n)]


def project(v, eq):
    if not eq and sum(max(0, t) for t in v) <= 1:
        return [max(0, t) for t in v]
    lo, hi = min(v)-2, max(v)
    for _ in range(70):
        mid = (lo+hi)/2
        if sum(max(0, t-mid) for t in v) > 1:
            lo = mid
        else:
            hi = mid
    return [max(0, t-hi) for t in v]


def check_point(s, w):
    x, p, l, z = w
    assert (len(x), len(p), len(l), len(z)) == (s.h, s.n, s.h, s.n)
    assert all(abs(u) <= s.limit for u in x)
    assert all(0 <= u <= s.limit for u in z)
    assert sum(l) == s.q and sum(p) <= s.q and min(l+p) >= 0


def compare(s, base, w):
    n, m, h = s.n, s.m, s.h
    x, p, l, z = [[t/s.q for t in v] for v in w]
    fx, fp, fl = direct(x, n), direct(p, n), direct(l, n, 1)
    fxz = direct([a*b for a, b in zip(fx, z)], n, 1)
    gx = [32*m*fxz[i].real/n-4/m*sum(l[i+1:]) for i in range(h)]
    gp = [a.real-2*m*b for a, b in zip(fl, z)]
    gl = [j/(m*m)+int(j == 0)+4/m*sum(x[:j])-fp[j].real for j in range(h)]
    gz = [-2*m*(8*abs(a)**2/n-b) for a, b in zip(fx, p)]
    x1, p1, l1, z1 = [[old/s.q-g/(64*m) for old, g in zip(v, grad)]
                      for v, grad in zip(base, [gx, gp, gl, gz])]
    bd = 1/(2*m)
    target = ([min(bd, max(-bd, t)) for t in x1],
              project(p1, False), project(l1, True),
              [min(bd, max(0, t)) for t in z1])
    got = s.advance(base, w)
    check_point(s, got)
    err = max(abs(t/s.q-u) for v, y in zip(got, target) for t, u in zip(v, y))
    assert err < 1e-12
    expected = 2*m*(min(gl)-sum(max(0, -g/(2*m)) for g in gz)-1/(8*m**3))
    assert abs(float(s.value(w[0], w[1], 1))-expected) < 1e-10
    return got

def inner(a, b):
    return (sum(x*u+y*v for (x, y), (u, v) in zip(a, b)),
            sum(x*v-y*u for (x, y), (u, v) in zip(a, b)))


if __name__ == '__main__':
    rng = Random(928313)
    for m in (2, 4, 8):
        s = Solver(m)
        h, q, n = s.h, s.q, s.n
        a, b = [[(rng.randrange(100), rng.randrange(100)) for _ in range(n)]
                for _ in range(2)]
        assert inner(s.fft(a), b) == inner(a, s.fft(b, True))
        l = [rng.randrange(q//h) for _ in range(h)]
        l[0] += q-sum(l)
        w = ([rng.randint(-s.limit, s.limit) for _ in range(h)],
             [rng.randrange(q//n) for _ in range(n)], l,
             [rng.randrange(s.limit) for _ in range(n)])
        check_point(s, w)
        for _ in range(3):
            y = compare(s, w, w)
            w = compare(s, w, y)
        print('Exact adjoint and six direct DFT checks at m =', m)
    s = Solver(2)
    r = s.solve()
    assert Fraction(27701712, 10000000) < r < Fraction(27701713, 10000000)
    print('Rate 2, all', s.iters, 'iterations. Fraction SHA-256')
    print(sha256(str(r).encode('ascii')).hexdigest())
