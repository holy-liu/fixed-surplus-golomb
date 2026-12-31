"""Integer proof of the one-sided spline bound. See Envelope.pdf.
No floating point or external packages. Run with assertions enabled.
"""
from fractions import Fraction as F
from math import comb
from pathlib import Path
import json
from verify_effective import (Q, BASE, DEN, products, pieces, above,
                              int_square, contribution)

if not __debug__:
    raise SystemExit("Enable assertions")


def subdivisions(row, depth=0):
    """Return the greatest depth used to prove the polynomial nonnegative."""
    if min(row) >= 0:
        return depth
    assert depth < 16 and min(row[0], row[-1]) >= 0
    lo = [sum(comb(i, j)*row[j] for j in range(i+1)) << (5-i) for i in range(6)]
    hi = [sum(comb(5-i, j-i)*row[j] for j in range(i, 6)) << i for i in range(6)]
    return max(subdivisions(lo, depth+1), subdivisions(hi, depth+1))


def pulse(j):
    # 800 times B3(j/20), via second powers of positive parts.
    return sum((-1)**i * comb(3, i) * max(j-20*i, 0)**2 for i in range(4))


def check_basis():
    # Each correlation cell is quintic. Six distinct samples determine it.
    # Boole's rule integrates the products of quadratics exactly on every
    # panel of length 1/5 since all shifted knots are panel boundaries.
    origin = [0, 0, 1, 0, 0, 0]
    a = list(pieces(origin))[0:3]
    for j in range(3):
        for k in range(6):
            offset = 20*j+4*k
            total = sum(w*pulse(4*q+i)*pulse(4*q+i+offset)
                        for q in range(15)
                        for i, w in enumerate((7, 32, 12, 32, 7)))
            integral = F(total, 450*800**2)
            bernstein = sum(comb(5,i)*k**i*(5-k)**(5-i)*a[j][i]
                            for i in range(6))
            assert F(bernstein, 120*5**5) == integral
    print("The pulse correlation passes all eighteen exact quadrature tests.")


def square_alt(v, pad):
    # Independently contract the banded Gram matrix of translated B3.
    y = [Q, Q]+v if pad else v
    result = sum(c*sum(x*z for x, z in zip(y, y[d:]))
                 for d, c in enumerate((66, 52, 2)))
    if pad:
        result += 148*Q*Q-240*Q*sum(y)
    return result


def full(w, v, left):
    a = list(pieces(products(w, v, left)))
    assert len(a) == len(v)+2
    assert a[-1][-1] == 0
    assert all(x[-1] == y[0] for x, y in zip(a, a[1:]))
    return a


def main():
    check_basis()
    data = json.loads(Path(__file__).with_name("envelope.json").read_text())
    w, p = data["w"], data["p"]
    assert data["Q"] == Q == 10**13
    assert len(w) == 800 and len(p) == 864 and sum(w) == Q
    assert all(type(x) is int for x in w+p)
    assert square_alt(w, False) == int_square(w)
    assert square_alt(p, True) == int_square(p, Q, True)
    C = full(w, w, 0)
    J = F(int_square(w), BASE)
    assert J == F(C[0][0], BASE) > 0
    assert sum(sum(row) for row in C) == 3*BASE
    levels = [subdivisions(row) for row in C]
    print("Autocorrelation certified on", len(C), "cells, maximum depth", max(levels))
    L = full(w, p, Q)
    I = F(sum(above(poly) for poly in L), DEN*BASE)
    term = F(int_square(p, Q, True), BASE) + 4*I
    assert term == contribution(w, p)
    B = F(sum((2*i+3)*x for i, x in enumerate(w)), 2*Q) + term
    print("Positive part bounded on", len(L), "cells.")
    print("J =", J)
    print("Upper bound on B =", B)
    U = F(3099027946, 10**9)
    assert 0 < 32*J*B < U**2
    print("32 J B < (3099027946/1000000000)^2.")


if __name__ == "__main__":
    main()
