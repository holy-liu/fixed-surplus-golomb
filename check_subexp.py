"""Independent finite checks for subexp.py. No third-party packages."""
from itertools import combinations
from random import Random

from subexp import (bands, bandwidth, count, count_weight, divide, frequencies, layout,
                    minimum, packing_bound, table, threshold, triangle_order)


def direct(n, b, fixed=None):
    counts = [0]*(n+1)
    fixed = fixed or {}
    for bits in range(1 << n):
        if any((bits >> i) & 1 != v for i, v in fixed.items()):
            continue
        a = bits.bit_count()
        if a > b and all((bits & (bits >> d)).bit_count() <= a-b for d in range(1, n)):
            counts[a] += 1
    return counts


def test_counts():
    rows, terms = 0, 0
    for n in range(1, 12):
        for b in range(1, n+2):
            expected = direct(n, b)
            assert count(n, b) == sum(expected)
            for a in range(b+1, n+1):
                assert count_weight(n, b, a) == expected[a]
                rows += 1
                if n <= 8:
                    for first in (1, 2, 3):
                        assert count_weight(n, b, a, first=first) == expected[a]
                        terms += 1
    for n in range(3, 10):
        for b in range(1, n):
            for fixed in ({0: 1, n-1: 1}, {1: 0}, {n-2: 1}, {0: 0, 1: 1}):
                assert count(n, b, fixed, first=2) == sum(direct(n, b, fixed))
                terms += 1
    assert any(k < len(s) for s, k in bands(18, 3, 4, 1)[1])
    print("Weight-by-weight direct comparisons:", rows)
    print("Forced early band splits, including pinned positions:", terms)


def test_table():
    rng = Random(31)
    trials = 0
    for n in range(4, 15):
        for _ in range(15):
            a = rng.randrange(2, n+1)
            g = rng.randrange(1, a)
            part = [rng.randrange(3) for d in range(n)]
            good = tuple(d for d in range(1, n) if part[d] == 1)
            bad = tuple(d for d in range(1, n) if part[d] == 2)
            order = list(range(n))
            rng.shuffle(order)
            w = bandwidth(order, good+bad)
            val = table(n, a, g, good, bad, {}, (order, w))
            direct_count = 0
            for positions in combinations(range(n), a):
                p = set(positions)
                if all(sum(x+d in p for x in p) <= g for d in good) and all(
                        sum(x+d in p for x in p) > g for d in bad):
                    direct_count += 1
            assert direct_count == val
            trials += 1
    print("Mixed lag tests in shuffled orders:", trials)


def test_large():
    # A synthetic band where the analytical cap strictly truncates the sum.
    n = 10**12
    b = n//4
    D = n//8
    assert D >= threshold(n, b)
    cap = packing_bound(n, D)
    assert cap < D
    print("Analytical band check at n =", n, "width =", D, "cap =", cap)
    # Check both a nontrivial modular choice and the mixed-radix bound.
    n = 24**3*5
    lags = (1, 2, n//5, n//3)
    m = 3
    ff = frequencies(n, lags, m)
    assert ff == [1, 120, 2880]
    order = triangle_order(n, ff)
    q = 8*m
    def key(i):
        return sum(min(i*k % n, (-i*k) % n) for k in ff)
    for d in lags:
        assert all(2*m*m*abs(key(i+d)-key(i)) <= (m*m+2*m)*n for i in range(n-d))
    hist = {}
    for i in order:
        digits = tuple(q*((k*i) % n)//n for k in ff)
        hist[digits] = hist.get(digits, 0)+1
    assert len(hist) == q**m and all(v == 5 for v in hist.values())
    print("Mixed-radix frequencies", ff, "digit cells", len(hist))
    n = 1009
    lags = (1, 2, n-1)
    order, w = layout(n, lags)
    assert sorted(order) == list(range(n)) and w == bandwidth(order, lags) <= 5
    print("Bandwidth check on 1009 sites:", w)


def test_space():
    tries = 0
    for n in range(3, 9):
        for good, bad in [((1,), ()), ((2,), (1,)), ((), (2,)), ((), ())]:
            for fixed in ({}, {0: 1, n-1: 0}):
                order = list(range(n))
                bw = max(good+bad, default=0)
                args = (n, n//2+1, 1, good, bad, fixed, (order, bw))
                assert divide(*args) == table(*args)
                tries += 1
    assert count(5, 2, first=2, engine=divide) == sum(direct(5, 2))
    assert minimum(2, engine=divide)[0] == 3
    print("Polynomial-space comparisons:", tries)


def test_minima():
    results = []
    for b, ref in enumerate((1, 3, 6, 9, 13), 1):
        d, g, A = minimum(b)
        assert d == ref == A[-1]-A[0] and len(A) == b+g and g >= 1
        assert all(sum(x+y in A for x in A) <= g for y in range(1, d+1))
        results.append(d)
    print("Exact minima through b = 5:", results)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    test_counts()
    test_table()
    test_large()
    test_minima()
    test_space()
