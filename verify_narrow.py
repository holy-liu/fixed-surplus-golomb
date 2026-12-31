"""Check both profile bounds with integer arithmetic and match the Lean data."""
from pathlib import Path
import json
import re

root = Path(__file__).resolve().parent
data = json.loads((root / 'narrow.json').read_text(encoding='utf-8'))
modules = ['NarrowX', 'NarrowV', 'DataW', 'NarrowW', 'DataP', 'NarrowP', 'Narrow']
lean = '\n'.join((root / f'{name}.lean').read_text(encoding='utf-8')
                 for name in modules)
Q, D = data['Q'], data['D']
assert Q > 0 and D > 0
assert f'def Q : ℤ := {Q}\n' in lean
assert f'def D : ℤ := {D}\n' in lean


def dot(a, b, j=0):
    return sum(x*y for x, y in zip(a, b[j:]))


def coefficients(name):
    pattern = r'def ' + name + r'Data : List \(List ℤ\) := (\[.*?\])\n\ndef '
    group = re.search(pattern, lean, re.S)
    assert group and group[0].endswith('\n\ndef ')
    blocks = json.loads(group[1])
    assert all(len(block) == 64 for block in blocks)
    return [x for block in blocks for x in block]


def correlations(first, second, a, b):
    tag = first + second
    n = len(a)
    pos, neg = coefficients(tag), coefficients('low' + tag)
    assert len(pos) == len(neg) == n and neg[0] == 0
    assert pos == [dot(a, b, j) for j in range(n)]
    if a == b:
        assert neg[1:] == pos[:0:-1]
    else:
        assert neg == [dot(b, a, n-j) for j in range(n)]
    return pos


def checked(side, names):
    row = data[side]
    a, b, m = row['a'], row['b'], row['m']
    assert 0 < len(a) == len(b) and m > 0
    for tag, v in zip(names, [a, b]):
        assert v == coefficients(tag)
    assert f'def m{names[0]} : ℕ := {m}\n' in lean
    return a, b, m


x, v, r = checked('lower', 'xv')
L = data['lower']['L']
assert max(map(abs, x)) <= Q
xx, vv = correlations('x', 'x', x, x), correlations('v', 'v', v, v)
xx.append(0)
vv.append(0)
diag = [14, -1] + [0]*(len(x)-1)
lo = min((12*j + diag[j]*r*r)*Q*Q + 24*Q*sum(x[:j])
         - 24*(xx[j] + vv[j]) for j in range(len(x)+1))
assert 12*L*r*Q*Q < 2*D*lo <= 12*(L+1)*r*Q*Q
print(f'Lower bound checked at {len(x)+1} lags, rate {r}.')
w, p, m = checked('upper', 'wp')
U = data['upper']['U']
ww, wp = correlations('w', 'w', w, w), correlations('w', 'p', w, p)
assert min(ww) >= 0 and sum(w) == Q and 4*wp[0] >= Q*Q
gain = sum(max(0, s) for s in wp)
cost = (Q*sum(i*a for i, a in enumerate(w))
        + dot(p, p) - 2*Q*sum(p) + 4*gain)
hi = m*m*dot(w, w) + 2*cost
assert (U-1)*m*Q*Q <= 2*D*hi < U*m*Q*Q
print(f'Upper bound checked at {len(w)} lags, rate {m}.')
assert L < U and f'def L : ℤ := {L}\n' in lean and f'def U : ℤ := {U}\n' in lean
print(f'{L}/{D} < kappa < {U}/{D}.')
