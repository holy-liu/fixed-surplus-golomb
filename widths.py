"""An exact small experiment with arbitrary fixed site orders.

For each set P of already read sites, count distinct Boolean functions
of the remaining bits. The optimum worst layer over all orders is a
minimax path problem on subsets. This script uses exponential time.
"""
from functools import lru_cache
from itertools import combinations


@lru_cache(None)
def mask(length, block):
    return ((1 << length) - 1) // ((1 << block) + 1)


def split(table, variables, position):
    """Set one variable in an integer truth table to zero and one."""
    length, block = 1 << variables, 1 << position
    keep = mask(length, block)
    lo, hi = table & keep, (table >> block) & keep
    while 2*block < length:
        keep = mask(length, 2*block)
        lo, hi = (lo | lo >> block) & keep, (hi | hi >> block) & keep
        block *= 2
    return lo, hi


def bits(x):
    while x:
        j = x & -x
        yield j.bit_length()-1
        x ^= j


def optimize(n, accepted):
    table = sum(1 << a for a in accepted)
    size = 1 << n
    rows = {0: {table}}
    peak = [1] * size
    last = [0] * size
    half = size
    for p in range(1, size):
        # For the least i in p, all bits below i are still free
        # in the parent table for p without i.
        i = (p & -p).bit_length()-1
        parent = p ^ (1 << i)
        k = n-p.bit_count()+1
        current = {r for t in rows[parent] for r in split(t, k, i)}
        if p % 2 == 0:
            rows[p] = current
        if 2*p.bit_count() == n:
            half = min(half, len(current))
        before, last[p] = min((peak[p ^ (1 << j)], j) for j in bits(p))
        peak[p] = max(before, len(current))
    order = []
    p = size-1
    while p:
        i = last[p]
        order.append(i)
        p ^= 1 << i
    order.reverse()
    # Directly group completions along the recovered order.
    p = 0
    profile = []
    for i in order:
        p |= 1 << i
        groups = {}
        for a in accepted:
            groups.setdefault(a & p, []).append(a & ~p)
        distinct = {tuple(sorted(g)) for g in groups.values()}
        if len(groups) < 1 << p.bit_count():
            distinct.add(())
        profile.append(len(distinct))
    assert max(profile) == peak[-1]
    return half, peak[-1], order, profile


def examine(n, b, selected):
    whole, terminal, patterns = [], [], set()
    for a in range(1 << n):
        w = a.bit_count()
        if w <= b:
            continue
        v = {d for d in range(1, n) if w - (a & (a >> d)).bit_count() < b}
        if not v:
            whole.append(a)
        if selected <= v:
            terminal.append(a)
        if v <= selected:
            patterns.add(tuple(sorted(v)))
    assert patterns == {t for j in range(1+len(selected))
                        for t in combinations(sorted(selected), j)}
    print(n, 'sites, surplus', b, 'selected distances', sorted(selected))
    print(len(patterns), 'exact failure patterns witnessed.')
    for name, words in [('G', whole), ('T', terminal)]:
        half, peak, order, profile = optimize(n, words)
        print(name, len(words), 'accepting words, least middle width', half,
              'least worst width', peak)
        print('Order', order)
        print('Widths after each step', profile)


if __name__ == '__main__':
    examine(14, 4, {1, 2, 3, 4})
