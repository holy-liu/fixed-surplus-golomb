"""Pure-integer tests for two more signs of the optimizing residual."""
from pathlib import Path
import json

root = Path(__file__).resolve().parent
data = json.loads((root / 'further.json').read_text(encoding='utf-8'))
bounds = json.loads((root / 'narrow.json').read_text(encoding='utf-8'))
Q, D = data['Q'], data['D']
assert D == bounds['D'] == 10**9 and Q > 0
U = bounds['upper']['U']
assert U == 3099029788


def ac(a, j):
    return sum(x*y for x, y in zip(a, a[j:]))


def test(key, m, n, first, last, lo, hi, L, corrected):
    row = data[key]
    assert row['m'] == m and row['L'] == L
    assert row['lo'] == first and row['hi'] == last
    a, v = row['a'], row['b']
    assert len(a) == len(v) == n
    for i, x in enumerate(a):
        if first <= i < last:
            assert lo*Q <= x <= hi*Q
        else:
            assert abs(x) <= Q
    diag = ([14, -1] if corrected else [12, 0]) + [0]*(n-1)
    value = min((12*j + diag[j]*m*m)*Q*Q + 24*Q*sum(a[:j])
                - 24*(ac(a, j) + ac(v, j)) for j in range(n+1))
    assert 12*L*m*Q*Q < 2*D*value <= 12*(L+1)*m*Q*Q
    assert L > U
    B = max(-lo, hi)
    print(f'{key} on part of ({first}/{m}, {last}/{m}). '
          f'Integral > {L-U}/{8*(B-1)*D}.')


test('negative', 175, 1536, 223, 229, -12, 1, 3099033819, False)
test('positive', 206, 2176, 309, 346, -1, 20, 3099031373, True)
