"""Check both profile bounds with integer arithmetic and match the Lean data."""
from pathlib import Path
import json
import re

root = Path(__file__).resolve().parent
data = json.loads((root / 'bounds.json').read_text(encoding='utf-8'))
lean = (root / 'VerifiedRange.lean').read_text(encoding='utf-8')
Q, D = data['Q'], data['D']
assert Q > 0 and D > 0
assert f'def Q : ℤ := {Q}\n' in lean
assert f'def D : ℤ := {D}\n' in lean


def dot(a, b, j=0):
    return sum(x*y for x, y in zip(a, b[j:]))


def checked(side, names):
    row = data[side]
    a, b, m = row['a'], row['b'], row['m']
    assert 0 < len(a) == len(b) and m > 0
    for tag, v in zip(names, [a, b]):
        group = re.search(r'def ' + tag + r' : List ℤ := \[([^]]*)\]', lean)
        assert group and v == list(map(int, group[1].split(',')))
    assert f'def m{names[0]} : ℕ := {m}\n' in lean
    return a, b, m


x, v, r = checked('lower', 'xv')
L = data['lower']['L']
assert max(map(abs, x)) <= Q
lo = min((j + (r*r if j == 0 else 0))*Q*Q + 2*Q*sum(x[:j])
         - 2*(dot(x, x, j) + dot(v, v, j)) for j in range(len(x)+1))
assert L*r*Q*Q < 2*D*lo <= (L+1)*r*Q*Q
print(f'Lower bound checked at {len(x)+1} lags, rate {r}.')
w, p, m = checked('upper', 'wp')
U = data['upper']['U']
assert min(w) >= 0 and sum(w) == Q and 4*dot(w, p) >= Q*Q
gain = sum(max(0, dot(w, p, j)) for j in range(len(w)))
cost = (Q*sum(i*a for i, a in enumerate(w))
        + dot(p, p) - 2*Q*sum(p) + 4*gain)
hi = m*m*dot(w, w) + 2*cost
assert (U-1)*m*Q*Q <= 2*D*hi < U*m*Q*Q
print(f'Upper bound checked at {len(w)} lags, rate {m}.')
assert L < U and f'def L : ℤ := {L}\n' in lean and f'def U : ℤ := {U}\n' in lean
print(f'{L}/{D} < kappa < {U}/{D}.')
