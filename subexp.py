"""Exact fixed-surplus Golomb counts by layered inclusion-exclusion.

Python 3.10+, standard library.  See Subexponential.pdf for the proof.
The proved saving is asymptotic.  Large inputs can still be impractical.
"""
from itertools import combinations
from math import isqrt
import sys


def ceil_sqrt(a):
    return isqrt(a) + (isqrt(a)**2 < a)


def radius(n):
    return ceil_sqrt(2*n*(4*n-1).bit_length())


def cutoff(b):
    """A feasible number of sites for b >= 2, using only integers."""
    if b == 1:
        return 2
    n = 4*b
    while n-4*b < 3*radius(n):
        n += 1
    return n


def threshold(n, b):
    h = ceil_sqrt(n)
    delta = max(0, n-4*b)
    L = h + ceil_sqrt(n*((n+h-1)//h + 3*h + delta))
    return max(h, 4*L + 2*delta, ceil_sqrt(16*n*delta))


def packing_bound(n, D):
    """Requires D >= threshold(n,b) and correctness at every lag below D."""
    w = D*D//(48*n) + 1
    return ((D+w-1)//w) * (8*n*n//(D*D))


def bands(n, b, a, first=None):
    """Lags at or above n-g cannot violate the cap g=a-b."""
    g = a-b
    limit = n-g
    D0 = threshold(n, b)
    D = D0 if first is None else min(D0, max(1, first))
    base = tuple(range(1, min(limit, D)))
    groups = []
    while D < limit:
        block = range(D, min(2*D, limit))
        cap = min(len(block), (a*(a-1)//2)//(g+1))
        if D >= D0:
            cap = min(cap, packing_bound(n, D))
        groups.append((block, cap))
        D *= 2
    return base, groups


def frequencies(n, lags, m):
    """Integer frequencies or None if the prescribed search exceeds its budget."""
    Q = 8*m
    A = m*m
    if Q > n:
        return None
    freq = [1]
    while len(freq) < m:
        q = freq[-1]
        active = [d for d in lags if A*q*d > n]
        for new in range(Q*q, n//Q+1, Q*q):
            if all(A*min((new*d) % n, (-new*d) % n) <= n for d in active):
                freq.append(new)
                break
        else:
            return None
    return freq


def triangle_order(n, freq):
    def key(i):
        return sum(min(q*i % n, (-q*i) % n) for q in freq)
    return sorted(range(n), key=key)


def bandwidth(order, lags):
    n = len(order)
    pos = [0]*n
    for j, i in enumerate(order):
        pos[i] = j
    return max((abs(pos[i+d]-pos[i]) for d in lags for i in range(n-d)), default=0)


def layout(n, lags):
    """Try the proof orderings and the ordinary order. Use the smallest bandwidth."""
    order = list(range(n))
    w = max(lags, default=0)
    for m in range(1, (n-1).bit_length()+1):
        freq = frequencies(n, lags, m)
        if freq is not None:
            trial = triangle_order(n, freq)
            v = bandwidth(trial, lags)
            if v < w:
                order, w = trial, v
    return order, w


def table(n, a, g, good, bad, fixed, order_width=None):
    """Count words of weight a. Selected bad lags must have at least g+1 pairs."""
    lags = good + bad
    order, w = layout(n, lags) if order_width is None else order_width
    past = [0]*n
    for i, v in enumerate(order):
        past[v] = i
    incoming = [[] for _ in order]
    for k, d in enumerate(lags):
        for u in range(n-d):
            i, j = sorted((past[u], past[u+d]))
            if j-i > w:
                raise ValueError("Invalid bandwidth bound")
            incoming[j].append((k, 1 << (j-i-1)))
    mask = (1 << w)-1
    start = (0, 0, (0,)*len(lags))
    counts = {start: 1}
    for i, v in enumerate(order):
        nxt = {}
        choices = (fixed[v],) if v in fixed else (0, 1)
        for (suffix, weight, hist), ways in counts.items():
            new_suffix = (suffix << 1) & mask
            for bit in choices:
                weight1 = weight + bit
                if not weight1 <= a <= weight1+n-i-1:
                    continue
                if bit:
                    new = list(hist)
                    for k, indicator in incoming[i]:
                        if suffix & indicator:
                            new[k] = min(g+1, new[k]+1)
                    if any(t > g for t in new[:len(good)]):
                        continue
                    hist1 = tuple(new)
                else:
                    hist1 = hist
                state = ((new_suffix | bit) & mask, weight1, hist1)
                nxt[state] = nxt.get(state, 0) + ways
        counts = nxt
        if not counts:
            break
    return sum(ways for (_, weight, hist), ways in counts.items()
               if weight == a and all(t > g for t in hist[len(good):]))


def divide(n, a, g, good, bad, fixed, order_width=None):
    """Polynomial-space alternative. Keep exact edge counts before thresholding."""
    lags = good + bad
    order, w = layout(n, lags) if order_width is None else order_width
    colors = {d: k for k, d in enumerate(lags)}
    r = len(lags)
    if w < bandwidth(order, lags):
        raise ValueError("Invalid bandwidth bound")

    def assignments(vertices):
        free = [v for v in vertices if v not in fixed]
        for mask in range(1 << len(free)):
            values = {v: fixed[v] for v in vertices if v in fixed}
            values.update({v: (mask >> i) & 1 for i, v in enumerate(free)})
            yield values

    def cost(part, outer):
        # Count internal edges once and all edges from part to fixed ancestors.
        ans = [0]*(r+1)
        for u, bit in part.items():
            if not bit:
                continue
            ans[-1] += 1
            for d, j in colors.items():
                ans[j] += part.get(u+d, 0)+outer.get(u+d, 0)+outer.get(u-d, 0)
        return tuple(ans)

    # Independent enumeration of possible target vectors.
    def box(low, high):
        if any(u > v for u, v in zip(low, high)):
            return
        size = 1
        for u, v in zip(low, high):
            size *= v-u+1
        for t in range(size):
            digits = []
            for u, v in zip(low, high):
                t, val = divmod(t, v-u+1)
                digits.append(u+val)
            yield tuple(digits)

    def exact(left, right, outer, target):
        s = right-left
        if target[-1] > s or any(t < 0 for t in target):
            return 0
        if s <= max(1, w):
            return sum(cost(p, outer) == target for p in assignments(order[left:right]))
        cut = left+(s-w)//2
        result = 0
        for mid in assignments(order[cut:cut+w]):
            rest = tuple(t-c for t, c in zip(target, cost(mid, outer)))
            if min(rest) < 0:
                continue
            pinned = outer | mid
            for one in box((0,)*(r+1), rest):
                two = tuple(t-u for t, u in zip(rest, one))
                count1 = exact(left, cut, pinned, one)
                if count1:
                    result += count1*exact(cut+w, right, pinned, two)
        return result

    lower = (0,)*len(good)+(g+1,)*len(bad)+(a,)
    upper = tuple(min(g, n-d) for d in good)+tuple(n-d for d in bad)+(a,)
    return sum(exact(0, n, {}, target) for target in box(lower, upper))


def count_weight(n, b, a, fixed=None, first=None, engine=table):
    """Exact count, with optional bit restrictions and an earlier test split."""
    if not b < a <= n:
        return 0
    if fixed is None:
        fixed = {}
    base, groups = bands(n, b, a, first)

    def total(i, bad):
        if i < 0:
            return engine(n, a, a-b, base, bad, fixed)
        block, cap = groups[i]
        val = 0
        for k in range(cap+1):
            sign = (-1)**k
            for part in combinations(block, k):
                val += sign * total(i-1, bad+part)
        return val

    return total(len(groups)-1, ())


def count(n, b, fixed=None, first=None, engine=table):
    if b < 1 or n < 1:
        raise ValueError("Positive parameters required")
    if fixed is not None and any(i not in range(n) or v not in (0, 1)
                                 for i, v in fixed.items()):
        raise ValueError("Invalid fixed positions or bits")
    return sum(count_weight(n, b, a, fixed, first, engine)
               for a in range(b+1, min(n, n+1-b)+1))


def minimum(b, engine=table):
    """Return diameter, positive multiplicity and one optimal ruler."""
    if type(b) is not int or b < 1:
        raise ValueError("b must be a positive integer")
    if b == 1:
        return 1, 1, [0, 1]
    for n in range(2*b-1, cutoff(b)+1):
        for a in range(b+1, n+2-b):
            fixed = {0: 1, n-1: 1}
            if count_weight(n, b, a, fixed, engine=engine) == 0:
                continue
            for i in range(1, n-1):
                fixed[i] = 0
                if count_weight(n, b, a, fixed, engine=engine) == 0:
                    fixed[i] = 1
            marks = [i for i in range(n) if fixed[i]]
            return n-1, a-b, marks
    raise ArithmeticError("No ruler within the cutoff")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("Usage: python subexp.py b   (start with b=4)")
    print(minimum(int(sys.argv[1])))
