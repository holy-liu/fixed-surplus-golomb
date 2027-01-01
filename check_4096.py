"""Exact integer test of the hypotheses of Lag.Dyadic.from_corrected.

This program certifies the numerical data outside Lean. The proof of
the implication is in Corrected.lean. No floating point optimizer or
precomputed correlations are needed.
"""
import json
from pathlib import Path


def check():
    data = json.loads(Path(__file__).with_name("finer.json").read_bytes())
    row = data["lower"]
    a, b = row["a"], row["b"]
    m, q, d, lo = row["m"], data["Q"], data["D"], row["L"]
    if not all(type(t) is int for t in [m, q, d, lo] + a + b):
        raise ValueError("All inputs must be integers")
    if (len(a), len(b), m, q, d, lo) != (4096, 4096, 294, 10**13, 10**11, 309902703866):
        raise ValueError("Unexpected certificate parameters")
    if max(map(abs, a)) > q:
        raise ValueError("End row outside the unit box")

    prefix = 0
    margins = []
    for j in range(len(a)+1):
        corr = sum(a[i]*a[i+j] + b[i]*b[i+j] for i in range(len(a)-j))
        stencil = 14 if j == 0 else (-1 if j == 1 else 0)
        corrected = (12*j + stencil*m*m)*q*q + 24*(q*prefix - corr)
        margins.append(2*d*corrected - 12*lo*m*q*q)
        if j < len(a):
            prefix += a[j]
    gap = min(margins)
    if not 0 < gap <= 12*m*q*q:
        raise ArithmeticError("The claimed strict lower bound or precision failed")
    print("Tested lags 0 through", len(a), "at rate", m)
    print("Least integer margin", gap, "at lag", margins.index(gap))
    print(f"{lo}/{d} < kappa")


if __name__ == "__main__":
    check()
