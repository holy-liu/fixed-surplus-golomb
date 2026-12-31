"""Exact fixed-surplus diameter by a pruned count.

Python 3.10+. Run 'python adaptive.py 4' for an example. The folded
ordering and the recurrence are described in Pruned.pdf. Exponential
work can still occur on small instances before any asymptotic saving.
"""
from functools import partial
import sys

from subexp import bandwidth, divide, frequencies, table, triangle_order


def folded(n, selected):
    """Use the deepest successful trial. Depths above n//8 always fail."""
    for depth in range(n//8, 0, -1):
        freq = frequencies(n, selected, depth)
        if freq is not None:
            order = triangle_order(n, freq)
            return order, bandwidth(order, selected)
    return list(range(n)), max(selected, default=0)


def prune(n, forced):
    """Descend to the first child and use an explicit stack to avoid recursion."""
    # Each return record stores d, the current tuple of distances and
    # either None (waiting for the first child) or its positive count.
    stack = []
    d, selected = n-1, ()
    while True:
        while d:
            stack.append((d, selected, None))
            d -= 1
        result = forced(selected)
        while stack:
            last, prev, left = stack.pop()
            if left is not None:
                if not 0 <= result <= left:
                    raise ArithmeticError('Inconsistent forced count')
                result = left-result
            elif result:
                stack.append((last, prev, result))
                d, selected = last-1, prev+(last,)
                break
        else:
            return result


def count(n, b, fixed=None, engine=table):
    """Count words on n sites. Values in fixed are bits at given site indices."""
    if type(n) is not int or type(b) is not int or n < 1 or b < 1:
        raise ValueError('Use positive integers for n and b')
    fixed = {} if fixed is None else dict(fixed)
    if any(type(i) is not int or not 0 <= i < n or v not in (0, 1)
           for i, v in fixed.items()):
        raise ValueError('Invalid bit pins')
    if b >= n:
        return 0

    def forced(selected):
        layout = folded(n, selected)
        return sum(engine(n, a, a-b, (), selected, fixed, layout)
                   for a in range(b+1, n+1))

    return prune(n, forced)


def minimum(b, engine=table):
    """Return the least diameter, multiplicity and an optimal word of marks."""
    if type(b) is not int or b < 1:
        raise ValueError('Use a positive integer for b')
    query = partial(count, b=b, engine=engine)
    for n in range(1, b*b+2):
        if not query(n):
            continue
        pins = {}
        for i in range(n):
            pins[i] = 0
            if not query(n, fixed=pins):
                pins[i] = 1
        marks = [i for i in range(n) if pins[i]]
        return n-1, len(marks)-b, marks
    raise ArithmeticError('No ruler within the quadratic cutoff')


if __name__ == '__main__':
    if len(sys.argv) != 2:
        raise SystemExit('Usage: python adaptive.py b')
    print(minimum(int(sys.argv[1])))
