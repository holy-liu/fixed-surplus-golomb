"""Independent small cases and structural checks for adaptive.py."""
from adaptive import count, minimum, folded, prune, divide
from random import Random


def direct(n, b, fixed):
    word = []
    for a in range(1 << n):
        if a.bit_count() <= b or any((a >> i & 1) != z for i, z in fixed.items()):
            continue
        bad = frozenset(d for d in range(1, n)
                        if (a & (a >> d)).bit_count() + b > a.bit_count())
        word.append(bad)
    return word


def check_tree(n, fam):
    seen = set()

    def value(selected):
        assert selected not in seen
        seen.add(selected)
        for i, d in enumerate(selected):
            assert any(set(selected[:i]) <= bad and min(bad, default=n) >= d
                       for bad in fam)
        return sum(set(selected) <= bad for bad in fam)

    val = prune(n, value)
    assert val == fam.count(frozenset())
    return val, len(seen)


def run():
    gen = Random(5312)
    cases = small = leaves = 0
    for n in range(1, 11):
        for b in range(1, n+1):
            for pins in ({}, {i: gen.randrange(2) for i in gen.sample(range(n), n//3)}):
                expected, calls = check_tree(n, direct(n, b, pins))
                assert count(n, b, pins) == expected
                cases += 1
                leaves += calls
                if n <= 7:
                    assert count(n, b, pins, engine=divide) == expected
                    small += 1
    print('Direct count comparisons including fixed bits', cases)
    print('Distinct terminal nodes with witness checks', leaves)
    print('Polynomial-space comparisons', small)
    for n in range(2, 212):
        lags = tuple(gen.sample(range(1, n), min(6, n-1)))
        order, width = folded(n, lags)
        assert sorted(order) == list(range(n))
        rank = {v: i for i, v in enumerate(order)}
        assert all(abs(rank[i+d]-rank[i]) <= width
                   for d in lags for i in range(n-d))
    print('Order and width checks', 210)
    for b, diameter in enumerate([1, 3, 6, 9, 13], 1):
        s, g, a = minimum(b)
        assert s == diameter and g >= 1 and len(a) == g+b
        assert a == sorted(set(a)) and a[0] == 0 and a[-1] == s
        assert all(sum(i+d in a for i in a) <= g for d in range(1, s+1))
        print('Optimal witness', b, s, g, a)


if __name__ == '__main__':
    run()
