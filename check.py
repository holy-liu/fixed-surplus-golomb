"""Finite, deterministic consistency checks. Python 3.10+, standard library."""
from itertools import product
from math import isqrt


def windows():
    checked = 0
    for N in range(2, 13):
        for A in range(1 << N):
            n = A.bit_count()
            r = [(A & (A >> d)).bit_count() for d in range(1, N)]
            b = n - max(r)
            x = [2 * (A >> i & 1) - 1 for i in range(N)]
            for d in range(1, N):
                c = sum(a * u for a, u in zip(x, x[d:]))
                ends = sum(x[:d]) + sum(x[-d:])
                assert 4 * (n - r[d - 1]) == N + d + ends - c
            for m in range(1, N // 2 + 1):
                h = 2 * m
                e = sum((((A << (h - 1)) >> j & ((1 << h) - 1)).bit_count() - m) ** 2
                        for j in range(N + h - 1))
                assert m * (m - 1) * (h - 1) <= 3 * e
                assert e <= (N + h - 1) * m * m - b * h * (h - 1)
                assert 3 * (h - 1) * (4 * b - N) <= 3 * N + (4 * m + 2) * (h - 1)
            checked += 1
    print("Binary words, all lags and all allowed even windows:", checked)


def rows(p):
    residues = {x * x % p for x in range(1, p)}
    chi = [0] + [1 if j in residues else -1 for j in range(1, p)]
    return [chi[t:] + chi[:t] for t in range(p)]


def segments(p, k, r):
    yield k, range(p - r)
    yield k + 1, range(p - r, p)


def profile():
    count = cols = 0
    primes = [p for p in range(3, 160, 8)
              if all(p % q for q in range(2, isqrt(p) + 1))]
    for p in primes:
        R = rows(p)
        for d in range(1, 5 * p):
            k, r = divmod(d, p)
            if pow(2, k + 1, p) == 1 or (k and pow(2, k, p) == 1):
                continue
            completed = 0
            for j, I in segments(p, k, r):
                a = pow(2, j, p)
                hits = 0
                for x in I:
                    y = (x + r) % p
                    s = sum(R[t][x] * R[a * t % p][y] for t in range(p))
                    hit = (y == a * x % p)
                    assert s == (-1) ** j * (p * hit - 1)
                    hits += hit
                    cols += 1
                assert hits <= 1
                completed += (-1) ** j * (p * hits - len(I))
            # This uses the full t-sum including t=0. At r=0 the removed row
            # has a positive product, so its omission only helps.
            if d * 2 < p:
                assert d - completed >= p - d
            else:
                assert 2 * (d - completed) >= p
            count += 1
    print("Primes 3 mod 8:", primes)
    print("Completed column identities:", cols, "lag profiles:", count)


def cuts():
    p = 11
    R = rows(p)
    ts = [pow(2, i, p) for i in range(p - 1)]
    assert len(set(ts)) == p - 1
    m = len(ts)
    cases = 0
    for d in range(1, 4 * p):
        k, r = divmod(d, p)
        for j, I in segments(p, k, r):
            w = [sum(R[t][x] * R[t * pow(2, j, p) % p][(x + r) % p] for x in I)
                 for t in ts]
            total = 0
            for mask in range(1 << m):
                total += sum(w[i] for i in range(m) if all(
                    not (mask >> ((i + z) % m) & 1) for z in range(j)))
            assert (total << j) == sum(w) << m
            cases += 1
    print("Exact means over 1024 cut patterns on a 10-cycle:", cases)


def transfer():
    # Rational affine sign means w_i = (u*x_i + v) / den.
    # Evaluate every score multiplied by N*den**2 using integer arithmetic.
    cases = 0
    den = 4
    for N in range(2, 10):
        for x in product([-1, 1], repeat=N):
            for v in range(-den, den + 1):
                u = den - abs(v)
                w = [u * a + v for a in x]
                for d in range(1, N):
                    E = sum(x[:d]) + sum(x[-d:])
                    C = sum(a * b for a, b in zip(x, x[d:]))
                    Y = (den**2 * d + den * (sum(w[:d]) + sum(w[-d:]))
                         - sum(a * b for a, b in zip(w, w[d:])))
                    gain = N * Y + sum(w)**2 - N * u**2 * (d + E - C)
                    h = den + v - u
                    assert gain == (u * sum(x))**2 + N * (u * h * (E + 2*d) + h*h*d)
                    assert gain >= 0
                    cases += 1
    print("Affine sign comparisons:", cases)


def alignments():
    checked = 0
    for p in [11, 19, 43, 59]:
        L = next(j for j in range(1, p) if pow(2, j, p) == 1)
        for t, u in product(range(1, p), repeat=2):
            if u != t:
                vals = {(t - u) * pow(2, j, p) % p for j in range(L)}
                assert len(vals) == L and 0 not in vals
                checked += 1
    print("Ordered row pairs with unique alignment per offset:", checked)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    windows()
    profile()
    cuts()
    alignments()
    transfer()
