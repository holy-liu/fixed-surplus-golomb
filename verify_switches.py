"""Check the relaxed end rows in the sign-change argument, using integers."""
import json
from pathlib import Path

root = Path(__file__).resolve().parent
data = json.loads((root / 'switches.json').read_text(encoding='utf-8'))
Q = data['denominator']
assert Q > 0
D = 10**7
upper = 30991266
cases = [(52, 320, 32, 39, -4, 1, 31025000),
         (112, 760, 112, 122, -1, 6, 30991460)]
assert len(data['tests']) == len(cases)


def corr(v, d):
    return sum(a*b for a, b in zip(v, v[d:]))


for row, (m, n, start, stop, lo, hi, goal) in zip(data['tests'], cases):
    x, v = row['x'], row['v']
    assert row['m'] == m and len(x) == n == len(v)
    assert max(map(abs, x[:start]+x[stop:])) <= Q
    assert all(lo*Q <= t <= hi*Q for t in x[start:stop])
    level = min((j+(m*m if j == 0 else 0))*Q*Q
                + 2*Q*sum(x[:j])-2*(corr(x, j)+corr(v, j))
                for j in range(n+1))
    assert 2*D*level > goal*m*Q*Q and goal > upper
    excess = max(-lo, hi)-1
    print(f'Rate {m}, {n+1} tests, 2 * level > {goal}/{D}.')
    print(f'Interval [{start}/{m}, {stop}/{m}], '
          f'integral > {goal-upper}/{8*excess*D}.')
