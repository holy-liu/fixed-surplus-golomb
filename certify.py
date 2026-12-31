"""Check both bounds on the limiting constant using integer arithmetic only."""
import json
from pathlib import Path
from fractions import Fraction

def dot(a, b):
    return sum(x*y for x, y in zip(a, b))

def certificates(path, lo, hi):
    with open(path, encoding="utf-8") as stream:
        data = json.load(stream)
    Q, m = data['scale'], data['inverse_width']
    f, v = data['end'], data['auxiliary']
    a, b = data['window'], data['test']
    assert all(type(x) is int for x in [Q, m] + f + v + a + b)
    assert Q > 0 and m > 0 and len(f) == len(v) > 0
    assert all(abs(x) <= Q for x in f)
    scores = []
    for j in range(len(f) + 1):
        z = (m*m if j == 0 else j)*Q**2 + 2*Q*sum(f[:j])
        z -= 2*(dot(f, f[j:]) + dot(v, v[j:]))
        scores.append(z)
    lower = Fraction(min(scores), m*Q**2)
    print("Lower certificate, length", len(f), "tightest knot", scores.index(min(scores)))
    print("Lower bound on c =", lower)
    assert lower > lo
    P = sum(a)
    assert P > 0 and min(a) >= 0 and a == a[::-1] and len(b) >= len(a)
    r = [min(0, dot(a, b[j:])) for j in range(len(b))]
    E = -P*sum(y*(y+2*Q) for y in b) + 2*Q*(2*sum(r)-r[0])
    R = len(a)*P*Q**2 - 2*E
    assert R > 0
    upper2 = Fraction(4*dot(a, a)*R, P**3*Q**2)
    print("Upper certificate, window length", len(a), "test length", len(b))
    print("Upper bound on c squared =", upper2)
    assert upper2 < hi*hi
    print(f"Certified {lo} < c < {hi} given the analytic reductions.")

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    certificates(Path(__file__).with_name("weights.json"),
                 Fraction("1.54904"), Fraction("1.55310"))
