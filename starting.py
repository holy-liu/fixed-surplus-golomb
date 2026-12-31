"""Exact integer starting point. A full search is optional and can be very slow."""
from math import isqrt
from sys import argv


def lower(b):
    """Return floor(4*b - 3.099028818*sqrt(b) + 0.1311/sqrt(b))."""
    if type(b) is not int or b < 1:
        raise ValueError("Use a positive integer for b")
    a = 3099028818*b - 131100000
    # Largest nonnegative j with j^2*b*10^18 < a^2.
    j = isqrt((a*a-1)//(b*10**18))
    return 4*b-1-j


def minimum(b):
    """Search from the bound, with the two endpoint bits pinned."""
    from adaptive import count
    for d in range(lower(b), b*b+1):
        pins = {0: 1, d: 1}
        if not count(d+1, b, fixed=pins):
            continue
        for i in range(1, d):
            pins[i] = 0
            if not count(d+1, b, fixed=pins):
                pins[i] = 1
        marks = [i for i in range(d+1) if pins[i]]
        return d, len(marks)-b, marks
    raise ArithmeticError("No ruler within the quadratic cutoff")


if __name__ == '__main__':
    if len(argv) == 2:
        print(lower(int(argv[1])))
    elif len(argv) == 3 and argv[2] == '--search':
        print(minimum(int(argv[1])))
    else:
        raise SystemExit("Usage: python starting.py b [--search]")
