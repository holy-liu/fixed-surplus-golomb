"""Reference exact solver for positive b. Exponential time, arbitrary-width masks."""
from pathlib import Path
import sys


def solve(b):
    if type(b) is not int or b < 1:
        raise ValueError("b must be a positive integer")
    if b == 1:
        return 1, 1, [0, 1]
    cap = min(b*b, (1 << (8*b - 1).bit_length()) - 1)
    for s in range(2*b-2, cap+1):
        N = s+1
        if any(3*(2*m-1)*(4*b-N) > 3*N+(4*m+2)*(2*m-1)
               for m in range(1, N//2+1)):
            continue  # Finite window inequality in Proof.pdf, equation (1).
        for a in range((1 << s)+1, 1 << N, 2):
            if (a & ~(a >> 1)).bit_count() < b:
                continue
            g = a.bit_count() - b
            if g > 0 and all((a & (a >> d)).bit_count() <= g for d in range(2, N-g)):
                return s, g, [i for i in range(N) if a >> i & 1]
    raise ArithmeticError("The proved cutoff was reached without a witness")


def verify():
    log = Path(__file__).with_name("spans.log").read_text(encoding="utf-8").splitlines()
    assert log[-1] == "Complete through 38 sites"
    table = []
    for line in log[1:-1]:
        b, d, g, mask = line.split()
        b, d, g = map(int, (b, d, g))
        a = int(mask, 16)
        marks = [i for i in range(a.bit_length()) if (a >> i & 1)]
        assert b == 1 + len(table)
        assert marks[0] == 0 and marks[-1] == d and len(marks) == b+g and g >= 1
        pairs = [0]*(d+1)
        for i, x in enumerate(marks):
            for y in marks[i+1:]:
                pairs[y-x] += 1
        assert max(pairs) <= g
        table.append(d)
    assert len(table) == 12
    print("All 12 witnesses verified by listing pair distances.")
    for i in range(1, 8):
        assert solve(i)[0] == table[i-1]
    print("Reference search agrees for b = 1 through 7.")


if __name__ == "__main__":
    if len(sys.argv) == 2:
        print(solve(int(sys.argv[1])))
    else:
        if not __debug__:
            raise RuntimeError("Enable assertions.")
        verify()
