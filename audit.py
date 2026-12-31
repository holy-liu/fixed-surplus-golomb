"""Recompute both certificates. Only Python integers and fractions are used."""
from pathlib import Path
from fractions import Fraction
import json
import re

root = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def read(filename, module, keys, variables):
    data = json.loads((root / filename).read_text(encoding="utf-8"))
    assert data["scale"] == 10**11
    source = (root / module).read_text(encoding="utf-8")
    for name, var in zip(keys, variables):
        text = re.search(r"def " + var + r" : List Int := (\[.*?\])", source, re.S)
        assert all(type(x) is int for x in data[name])
        assert data[name] == json.loads(text.group(1))
    return data


def lower():
    data = read("profile.json", "Knots.lean", ["end", "auxiliary"], "fv")
    q, m = data["scale"], data["inverse_width"]
    f, v = data["end"], data["auxiliary"]
    assert m == 40 and len(f) == len(v) == 280 and max(map(abs, f)) <= q
    scores = []
    for j in range(len(f)+1):
        z = (m*m if j == 0 else j)*q*q + 2*q*sum(f[:j])
        z -= 2*(dot(f, f[j:]) + dot(v, v[j:]))
        scores.append(z)
    lo = Fraction(2*min(scores), m*q*q)
    assert lo > Fraction(3098433, 10**6)
    print("Minimum knot", scores.index(min(scores)), "numerator", min(scores))
    print("Lower bound on kappa", lo)


def upper():
    data = read("pair.json", "TwoWindows.lean",
                ["symmetric", "antisymmetric", "left", "odd"], "abpr")
    q = data["scale"]
    a, b, p, r = [data[i] for i in ("symmetric", "antisymmetric", "left", "odd")]
    assert len(a) == len(b) == 192 and len(p) == len(r) == 576
    assert a == a[::-1] and b == [-v for v in b[::-1]]
    s = sum(a)
    assert s > 0 and sum(b) == 0
    corr = [dot(a, a[j:])+dot(b, b[j:]) for j in range(len(a))]
    assert min(corr) > 0
    print("Smallest combined correlation numerator", min(corr))
    neg = [min(0, dot(a, p[j:]) + dot(b, r[j:])) for j in range(len(p))]
    e = -s*(dot(p, p) + dot(r, r) + 2*q*sum(p)) + 2*q*(2*sum(neg)-neg[0])
    w = len(a)*s*q*q - 2*e
    assert w > 0
    bound2 = Fraction(16*corr[0]*w, s**3*q**2)
    assert bound2 < Fraction(3099268, 10**6)**2
    print("Upper bound on kappa squared", bound2)


if __name__ == "__main__":
    lower()
    upper()
    print("Given the analytic reductions, 3.098433 < kappa < 3.099268.")
