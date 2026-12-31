"""Check thirty rulers, the short Bellman certificate and the exclusion at 27.

Run with Python 3.10 or newer and assertions enabled. No external packages.
Lower bounds outside the two exceptional cases are supplied by Values.lean,
MoreValues.lean and their dependencies. See Finite.md for the proof.
"""
from array import array
from pathlib import Path
import re

if not __debug__:
    raise SystemExit("Enable Python assertions")

ROOT = Path(__file__).resolve().parent
DIAMETERS = (1, 3, 6, 9, 13, 16, 20, 23, 26, 30, 33, 37, 40, 44, 48,
             51, 55, 58, 62, 66, 69, 73, 77, 80, 84, 88, 92, 95, 99, 103)
WEIGHTS = (950000, 897814, 822327, 728398, 624670, 522294, 421850, 331697,
           250100, 180975, 122259, 77786, 42906, 20488, 5124)


def check_marks():
    source = '\n'.join((ROOT / name).read_text(encoding='utf-8')
                       for name in ('Witness.lean', 'MoreMarks.lean'))
    print("b  diameter  marks  maximum multiplicity")
    for b, d in enumerate(DIAMETERS, 1):
        match = re.search(r'def a' + str(b) + r' : List ℕ := \[([\d, ]+)\]', source)
        a = list(map(int, match[1].split(',')))
        assert a == sorted(set(a)) and a[0] == 0 and a[-1] == d
        freq = [0] * (d + 1)
        for i, x in enumerate(a):
            for y in a[i+1:]:
                freq[y-x] += 1
        assert 0 < max(freq) <= len(a)-b
        assert f'theorem upper{b} : diameter {b} ≤ {d} :=' in source
        print(f'{b:2} {d:6} {len(a):7} {max(freq):10}')


def tables(weights, length, pin):
    """Reward for appending a one, then best future reward from each state."""
    m = 1 << len(weights)
    reward = [sum(weights)]
    for w in weights:
        reward += [v-w for v in reward]
    dp = [array('L', [0]) * m]
    for k in range(1, length+1):
        prev = dp[-1]
        row = array('L')
        for v in range(m):
            f = (v << 1) % m
            one = reward[v] + prev[f+1]
            row.append(one if pin and k == 1 else max(one, prev[f]))
        dp.append(row)
    return reward, dp


def check_seven():
    lam = (153, 119, 81, 56, 33, 17, 6)
    _, dp = tables(lam, 20, False)
    assert dp[20][0] == 3254 < 7 * sum(lam) == 3255
    source = (ROOT / 'Seven.lean').read_text(encoding='utf-8')
    digits = [int(z) for z in re.findall(r'\d+', source.split('def rows : List ℕ := [')[1]
                                         .split(']')[0])]
    assert len(digits) == len(dp)
    for level, digit in zip(dp, digits):
        assert max(level) < 4096
        assert sum(q << (12*i) for i, q in enumerate(level)) == digit
    print("Surplus 7, maximum 3254, required 3255.")


def u(x, d):
    return x.bit_count() - (x & (x >> d)).bit_count()


def check_twenty_seven():
    h = len(WEIGHTS)
    left, right = 38, 39
    assert left + h + right == 92
    reward, dp = tables(WEIGHTS, right, True)
    mask = (1 << h) - 1
    target = 27 * sum(WEIGHTS)
    centers = []
    for c in range(mask+1):
        rev = int(f'{c:015b}'[::-1], 2)
        base = sum(w*u(c, d) for d, w in enumerate(WEIGHTS, 1))
        t = base + dp[left][rev] + dp[right][c] - target
        if t >= 0:
            centers.append((c, rev, t))
    margin = max(t for c, rev, t in centers)
    assert margin == 42627 and min(WEIGHTS[:13]) > margin
    assert len(centers) == 1009

    def profiles(word, k, deficit, correction, out):
        """Enumerate all halves losing at most deficit against the best."""
        if k == 0:
            key = tuple(u(word, d)-v for d, v in enumerate(correction, 1))
            out[key] = max(deficit, out.get(key, -1))
            return 1
        state = word & mask
        need = dp[k][state] - deficit
        nxt = (word << 1) & mask
        count = 0
        extra = dp[k-1][nxt] - need
        if k > 1 and extra >= 0:
            count += profiles(word << 1, k-1, extra, correction, out)
        extra = reward[state] + dp[k-1][nxt+1] - need
        if extra >= 0:
            count += profiles((word << 1)+1, k-1, extra, correction, out)
        return count

    nleft = nright = 0
    for c, rev, t in centers:
        x, y = {}, {}
        common = tuple(u(c, d) for d in range(1, 10))
        nleft += profiles(rev, left, t, common, x)
        nright += profiles(c, right, t, (0,)*9, y)
        # Every valid join needs u(left) - u(center) + u(right) = 27.
        # Both losses together must be at most t. The stored slack
        # on each side equals t minus the smallest loss for that row.
        for row, left_slack in x.items():
            right_slack = y.get(tuple(27-i for i in row), -1)
            assert left_slack + right_slack < t
    assert (nleft, nright) == (306501, 372385)
    print(f"Surplus 27, margin {margin}, {len(centers)} centers, "
          f"{nleft} left halves, {nright} right halves, no compatible pair.")


if __name__ == '__main__':
    check_marks()
    check_seven()
    check_twenty_seven()
