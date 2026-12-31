# The limiting constant for fixed-surplus Golomb rulers

[Read the 13-page preprint](Limit.pdf) · [TeX](Limit.tex) · [Exact formula in Lean](Exact.lean) · [Numerical certificates in Lean](Weights.lean) · [Integer verifier](certify.py)

[Gupta and O'Bryant, Section 7, Problem 1](https://arxiv.org/pdf/2605.14229#page=14) ask how short an integer ruler can be if it has $g+b$ marks and each positive difference occurs at most $g$ times. Write $G(g,n)$ for the shortest diameter at fixed multiplicity and size, and minimize over positive $g$.

## Main result

The preprint gives a proof of convergence and an effective variational formula for the second-order term.

$$
D(b)=\min_{g\ge1}G(g,g+b)=4b-\kappa\sqrt b+o(\sqrt b),
\qquad 3.09808<\kappa<3.10620.
$$

The interval problem in the paper uses $c=\kappa/2$. The finite semidefinite programs of Section 6 determine the constant to arbitrary accuracy in principle. For each integer $m\ge2$,

$$
2A_m-2/m\le\kappa\le 2A_m+10/m.
$$

These programs are very large. Section 7 uses two smaller rational certificates for the displayed numerical bounds. Section 8 gives the same constant when the number of marks is prescribed and $n=2g+o(g/\log g)$.

The key construction reserves a short interval to cancel the errors in the autocorrelations of random balanced cells. For the reverse direction, average an arbitrary ruler on short intervals, then project its translates onto cells at the two ends. The resulting matrix constraint gives the matching limit.

**Scope.** The constant is specified by an effective limit. No elementary closed form is claimed. Section 9 gives a finite exact search for each positive integer $b$, with exponential cost. A simpler formula or structural classification of all minimizing rulers remains open here. This is an AI-assisted preprint developed with OpenAI Codex, pending independent review.

## Exact finite values

| $b$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| $D(b)$ | 1 | 3 | 6 | 9 | 13 | 16 | 20 | 23 | 26 | 30 | 33 | 37 |

[Exhaustive C search](spans.c) · [Witnesses and run log](spans.log) · [Arbitrary-width Python solver](solve.py)

The first set bit in a hexadecimal witness is site zero. For example, the witness for $b=12$ has 21 marks, diameter 37 and multiplicity at most 9. The log records each new surplus attained through 38 sites. These values are included without a claim of priority. See also [OEIS A393905](https://oeis.org/A393905) for small values with multiplicity prescribed.

## Verification boundary

| File | What is checked |
|---|---|
| [Exact.lean](Exact.lean) | For every positive $b$, the finite formula with cutoff $b^2$ gives the minimum diameter. The paper also proves a linear cutoff. |
| [Weights.lean](Weights.lean) | The kernel evaluates both integer inequalities on the supplied lists. |
| [Approximation.lean](Approximation.lean) | Two bounds for the taper in Section 6 and convergence **assuming** the stated two-sided estimates. |
| [SquareRoot.lean](SquareRoot.lean) | Eleven earlier lemmas, including the window estimate and affine score comparison. |

The probabilistic construction, Fourier bounds, passage to and from the matrix constraints and the analytic reductions to the numerical certificates are in the paper. Full formalization of the asymptotic theorems remains open.

Lean 4.33.1 and the Mathlib revision are pinned in [lakefile.toml](lakefile.toml) and [lean-toolchain](lean-toolchain). Each module has corresponding .log and .replay files. The original run used a local Mathlib checkout and one Lean thread. With a configured Lean installation, run the modules one at a time.

~~~sh
lake update
lake exe cache get
lake build Exact
lake env leanchecker --verbose Exact
lake build Weights
lake env leanchecker --verbose Weights
lake build Approximation
lake env leanchecker --verbose Approximation
lake build SquareRoot
lake env leanchecker --verbose SquareRoot
~~~

## Reproduce the checks

The Python scripts need only the standard library, version 3.10 or newer. Numerical optimization was used to discover the [weight lists](weights.json). Both verifiers work with the integers directly.

~~~sh
python certify.py
python solve.py
python solve.py 6
~~~

The first command reproduces [the rational bounds](certify.log). The second checks all witnesses by counting pair distances and independently repeats the small searches through $b=7$. The third returns the minimum diameter, multiplicity and a witness for a chosen surplus. Runtime grows exponentially. The full table was obtained with the following commands on x86 with POPCNT.

~~~sh
clang -O3 -mpopcnt spans.c -o spans
./spans 38
~~~

Use Tectonic on [Limit.tex](Limit.tex) to rebuild the new PDF. [SHA256SUMS](SHA256SUMS) covers the distributed files.

## Earlier note

The [earlier paper](Proof.pdf) and its [source](Proof.tex) prove order bounds with a different construction. They are retained for reference together with the [earlier tests](check.py) and [test log](check.log). The new proof is self-contained.
