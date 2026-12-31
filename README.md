# Analytic formulas for the fixed-surplus Golomb constant

[New paper, 15 pages](Dual.pdf) · [LaTeX](Dual.tex) · [Volume theorem in Lean](Volume.lean) · [Integer audit](audit.py) · [Companion paper](Limit.pdf)

[Gupta and O'Bryant, Section 7, Problem 1](https://arxiv.org/pdf/2605.14229#page=14) ask how short an integer ruler can be if it has $g+b$ marks and each positive distance occurs at most $g$ times. Let $G(g,n)$ denote the least diameter at fixed multiplicity and size. Write $D(b)=\min_{g\ge1}G(g,g+b)$.

## Main result

The new paper gives the expansion

$$
D(b)=4b-\kappa\sqrt b+O\left(b^{3/7}\sqrt{\log b}\right),
\qquad 3.098433<\kappa<3.099268 .
$$

The numerical bounds follow from explicit integer lists and the mathematical reductions in the two papers. The proofs are preprints developed with OpenAI Codex, pending independent review.

**Two expressions for the constant.** Section 3 gives an absolutely convergent series of elementary integrals. Stopping at $2Z_{2^k}$ gives a lower approximation with error at most $14/2^k$. The dimension grows rapidly. Sections 4 and 5 give a Fourier minimization principle in which the minimum is attained. An optimizing density satisfies $K(0)=\kappa/4$ in the first normalization. An elementary closed form is still unknown here.

**Sharper remainder.** Section 6 uses scalar spectral factorization to compress the auxiliary vectors to one. This controls their space cost as the grid is refined. The argument uses the finite profile construction and estimates in [the companion paper](Limit.pdf).

**Exact finite formula.** Section 8 defines a quartic on two real coordinates per site. A ruler of diameter at most $s$ exists exactly when the strict sublevel set has positive volume. There are also a rational polynomial moment test and a signed integral counting feasible sets. The expressions have polynomial description length and avoid listing candidate sets. Exact integration may still cost exponential time. No subexponential algorithm is claimed.

## What Lean checks

| File | Scope |
|---|---|
| [Volume.lean](Volume.lean) and [Exact.lean](Exact.lean) | The exact quartic volume criterion and minimum formula for **all** positive integers $b$, from the translated ruler definition. The formal cutoff is $b^2$. |
| [Series.lean](Series.lean) | Under the explicit finite-dimensional inequalities `ProfileBounds c`, the concrete integrals in Section 3 approximate $2c$ with error at most $14/2^k$ and their telescoping series converges absolutely to $2c$. |
| [LagDual.lean](LagDual.lean) | Separation into probabilities under the convexity and cap hypotheses, positivity for auxiliary directions, the finite Fourier test and the balance identity. |
| [SignedWindows.lean](SignedWindows.lean) | The signed window energy inequality under the row and combined lag hypotheses. |
| [Knots.lean](Knots.lean) and [TwoWindows.lean](TwoWindows.lean) | Integer tests for the lower and upper bounds. These use small batches to limit peak memory. |
| [Approximation.lean](Approximation.lean) | Taper estimates and convergence assuming the companion paper's two-sided approximation estimates. |
| [Weights.lean](Weights.lean) and [SquareRoot.lean](SquareRoot.lean) | Earlier numerical certificates and finite identities. |

**Update since the paper.** The integral series now has a formal proof conditional on the finite profile bounds. For every integer $m\ge 2$, these say that every point of the cube has some score at most $c$ and that some point has every score at least $c-6/m$. The module proves the perturbation and volume estimates directly for the stated quadratic scores, then the log-integral bound, truncation error and series identity. The connection of those hypotheses to the original ruler problem, the Fourier limit, asymptotic construction, analytic reductions to the certificates and alternative integral tests still rely on written proofs. The full asymptotic theorem has not been formalized. Each Lean source has a corresponding .log and .replay file. The original checks used Lean 4.33.1 with one Lean thread and the pinned Mathlib revision.

## Reproduce the checks

The standard-library [auditor](audit.py) checks that the actual Lean integers agree with [profile.json](profile.json) and [pair.json](pair.json). It verifies both numerical certificates by independent integer arithmetic. See [recorded output](audit.log). Run from the repository root with Python 3.10 or newer.

~~~sh
python audit.py
python solve.py
python solve.py 6
~~~

[solve.py](solve.py) is a reference exhaustive solver. Without an argument it checks all witnesses and repeats the small searches through $b=7$. With an argument it returns the least diameter, multiplicity and a list of marks. Runtime grows exponentially.

Use the pinned [toolchain](lean-toolchain) and [dependencies](lakefile.toml). For example, run the following commands one module at a time.

~~~sh
lake update
lake exe cache get
lake build Volume
lake env leanchecker --verbose Volume
lake build Series
lake env leanchecker --verbose Series
lake build LagDual
lake env leanchecker --verbose LagDual
lake build SignedWindows
lake env leanchecker --verbose SignedWindows
lake build Knots
lake env leanchecker --verbose Knots
lake build TwoWindows
lake env leanchecker --verbose TwoWindows
~~~

## Finite values

| $b$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| $D(b)$ | 1 | 3 | 6 | 9 | 13 | 16 | 20 | 23 | 26 | 30 | 33 | 37 |

The [C search](spans.c) records every new surplus through 38 sites. Site zero is the low bit of each mask in the [run log](spans.log). The table is included without a priority claim. [OEIS A393905](https://oeis.org/A393905) lists small examples with multiplicity prescribed.

~~~sh
clang -O3 -mpopcnt spans.c -o spans
./spans 38
~~~

## Files from previous stages

- [Companion paper](Limit.pdf) and [source](Limit.tex) establish the finite profile estimates and limiting constant. Its earlier numerical bounds can be checked with [certify.py](certify.py).
- [First note](Proof.pdf) and [source](Proof.tex) use a different construction for the order of the correction. Its [finite tests](check.py) are retained.

Build any paper with Tectonic on its LaTeX source. [SHA256SUMS](SHA256SUMS) covers this snapshot.
