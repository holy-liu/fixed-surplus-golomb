"""Rational approximation to the fixed-surplus variational constant.

The default m=2 runs all 4096*m**4 iterations of Transforms.pdf.
The guaranteed stopping time is deliberately conservative.
This reference uses only Python integers and fractions.
"""
from fractions import Fraction as Rat
from math import factorial
from argparse import ArgumentParser


def atan_inv(d, q):
    a = Rat(0)
    j = 0
    while True:
        t = Rat((-1)**j, (2*j+1)*d**(2*j+1))
        if abs(t)*q*1024 < 1:
            return a
        a += t
        j += 1


def root_table(n, q):
    """Approximate exp(-2 pi i j/n) for 0 <= j < n/2."""
    pi = 16*atan_inv(5, q)-4*atan_inv(239, q)
    degree = 1
    while factorial(degree+1) < 16*q*7**(degree+1):
        degree += 1
    ret = []
    for j in range(n//2):
        t = -2*pi*j/n
        a, b, term = Rat(0), Rat(0), Rat(1)
        for k in range(degree+1):
            if k % 4 == 0:
                a += term
            elif k % 4 == 1:
                b += term
            elif k % 4 == 2:
                a -= term
            else:
                b -= term
            term = term*t/(k+1)
        ret.append((round(q*a), round(q*b)))
    return ret


def transform(n, q):
    """Return the unnormalized butterfly map and its denominator."""
    assert n >= 2 and not (n & (n-1))
    roots = root_table(n, q)
    stages = []
    span = 2
    while span <= n:
        stages.append(roots[::n//span])
        span *= 2
    perm = [0]
    for _ in stages:
        perm = [2*i for i in perm] + [2*i+1 for i in perm]

    def run(a, adjoint=False):
        if adjoint:
            # Transpose the actual rational stages in reverse order.
            v = list(a)
            for row in reversed(stages):
                k = len(row)
                for start in range(0, n, 2*k):
                    for j, (r, s) in enumerate(row, start):
                        u, t = v[j]
                        x, y = v[j+k]
                        v[j] = (q*(u+x), q*(t+y))
                        v[j+k] = (r*(u-x)+s*(t-y), r*(t-y)-s*(u-x))
            return [v[i] for i in perm]
        v = [a[i] for i in perm]
        for row in stages:
            k = len(row)
            for start in range(0, n, 2*k):
                for j, (r, s) in enumerate(row, start):
                    u, t = v[j+k]
                    x, y = u*r-t*s, u*s+t*r
                    u, t = v[j]
                    u, t = q*u, q*t
                    v[j], v[j+k] = (u+x, t+y), (u-x, t-y)
        return v

    return run, q**len(stages)


def clip(a, d, lo, hi):
    return [min(hi, max(lo, x//d)) for x in a]


def simplex(a, d, q, equality):
    """Round the projection of a/d onto the simplex of mass q."""
    if not equality and sum(max(t, 0) for t in a) <= d*q:
        return [max(0, t//d) for t in a]
    r, k = -q*d, 0
    for t in sorted(a, reverse=True):
        if k*t <= r:
            break
        k += 1
        r += t
    w = [divmod(max(0, k*t-r), k*d) for t in a]
    if not equality:
        return [x for x, _ in w]
    diff = q - sum(x for x, _ in w)
    res = []
    for x, f in w:
        if diff and f:
            x += 1
            diff -= 1
        res.append(x)
    assert diff == 0
    return res


def prefixes(x):
    s = 0
    for i in x:
        yield s
        s += i

class Solver:
    def __init__(self, m):
        if m < 2 or m & (m-1):
            raise ValueError("The rate must be a power of two of at least two")
        self.m, self.n, self.h, self.q = m, 4*m*m, 2*m*m, (2*m)**32
        self.fft, self.t = transform(self.n, self.q)
        self.limit = self.q//(2*m)
        self.iters = 4096*m**4

    def start(self):
        n, h = self.n, self.h
        return [0]*h, [0]*n, [self.q//h]*h, [0]*n

    def apply(self, a, adjoint=False):
        return self.fft([(t, 0) for t in a]+[(0, 0)]*(self.n-len(a)), adjoint)

    def scores(self, x, p, scale):
        """Numerators of b and r with denominators scale*t and scale**2*n*t**2."""
        n, h, m, t = self.n, self.h, self.m, self.t
        assert scale % (m*m) == 0 and 4*t % m == 0
        fx = self.apply(x)
        fp = self.apply(p)
        b = [(scale//(m*m)*j+(scale if j == 0 else 0))*t
             + (4*t//m)*s-fp[j][0] for j, s in enumerate(prefixes(x))]
        d = scale*n*t*t
        r = [8*(a*a+c*c)-d*v for (a, c), v in zip(fx, p)]
        return b, r, fx

    def advance(self, base, point):
        """Round the projection at base using the field at point."""
        n, m, t, q = self.n, self.m, self.t, self.q
        x, p, lam, z = point
        x0, p0, l0, z0 = base
        b, r, fx = self.scores(x, p, q)
        dz = 32*q*n*t*t
        dl = 64*m*t
        dx = 2*q*n*t*t
        assert dx % (16*m*m) == 0
        ln = simplex([v*dl-w for v, w in zip(l0, b)], dl, q, True)
        zn = clip([v*dz+w for v, w in zip(z0, r)], dz, 0, self.limit)
        cl = self.apply(lam, adjoint=True)
        pn = simplex([v*dl+2*m*t*a-c[0] for v, a, c in zip(p0, z, cl)],
                     dl, q, False)
        uf = self.fft([(a*v, c*v) for (a, c), v in zip(fx, z)], True)
        ps = list(prefixes(reversed(lam)))[::-1]
        xn = clip([dx*v+(dx//(16*m*m))*s-c[0]
                   for v, s, c in zip(x0, ps, uf)], dx, -self.limit, self.limit)
        return xn, pn, ln, zn

    def value(self, x, p, count):
        scale = count*self.q
        b, r, _ = self.scores(x, p, scale)
        a = Rat(min(b), scale*self.t)
        excess = Rat(sum(max(0, v) for v in r), scale**2*self.n*self.t**2)
        return 2*self.m*(a-excess-Rat(1, 8*self.m**3))

    def solve(self, count=None):
        if count is None:
            count = self.iters
        assert count > 0
        w = self.start()
        sx, sp = w[:2]
        for _ in range(count):
            y = self.advance(w, w)
            w = self.advance(w, y)
            sx = [a+b for a, b in zip(sx, y[0])]
            sp = [a+b for a, b in zip(sp, y[1])]
        return self.value(sx, sp, count)


if __name__ == '__main__':
    arg = ArgumentParser(description=__doc__)
    arg.add_argument('m', nargs='?', type=int, default=2)
    arg.add_argument('--steps', type=int, default=None)
    opt = arg.parse_args()
    s = Solver(opt.m)
    answer = s.solve(opt.steps)
    print('Rational lower approximation', answer)
    print('Decimal display', float(answer))
    if opt.steps is None or opt.steps >= s.iters:
        print('Guaranteed error below', Rat(10, s.m**2))
    else:
        print('Short test only. The stated two-sided precision requires', s.iters, 'steps.')
