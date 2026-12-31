# A square-root saving for Golomb rulers with fixed surplus

[Read the nine-page preprint](Proof.pdf) · [TeX source](Proof.tex) · [Lean lemmas](SquareRoot.lean) · [Independent tests](check.py)

Gupta and O'Bryant ask in [Section 7, Problem 1](https://arxiv.org/pdf/2605.14229#page=14) how short an integer ruler can be if it has $g+b$ marks, each positive difference occurs at most $g$ times, and we can choose $g$. Let $G(g,n)$ be the minimum diameter for $n$ marks at multiplicity $g$.

## Result

For every sufficiently large integer $b$, optimizing over $g$ saves a term of order $\sqrt b$ from $4b$. Theorem 1 gives

$$
D(b)=\min_{g\ge 1}G(g,g+b)=4b-\Theta(\sqrt b).
$$

More precisely, the lower and upper limits of $(4b-D(b))/\sqrt b$ both lie in $[\sqrt 3,4\sqrt{2/3}]$. Corollary 5 gives the same bounds on the limiting ratios for $(n^2/g-G(g,n))/\sqrt g$ whenever $g\to\infty$ and $n=2g+o(g/\log g)$. In particular this applies to $G(g,2g)$.

**Scope.** This is an asymptotic partial answer to Problem 1. The exact minimum, the existence of the limiting ratio and the optimal constants remain unresolved here. The proof gives no small numerical threshold for applying its asymptotics. The note was developed with OpenAI Codex and has not undergone peer review.

## Why the square root appears

A window of length $h$ gives two error terms, of orders $N/h$ and $h$ on an interval of $N$ sites. Balancing them limits the possible saving. The main task is to obtain a saving of that size at all lags at once.

The construction uses rows of length $p$ near $\sqrt N$. Each is a translate of a quadratic character. Doubling the translation parameter controls products across the first few row boundaries. Cutting the resulting cycles into runs prevents long repetitions. A random sign on each run controls products between different runs. Biasing the end sites improves the constant.

Two points are useful when checking the proof.

- Lemma 2 is deliberately one-sided. A cut can remove a large positive product sum and only an upper bound is needed.
- Theorem 4 prescribes the number of marks. It changes the mean of each sign, preserves an explicit inequality for every lag, and corrects the remaining random size error.

The construction uses ordinary integer differences. For related modular constructions see [Gupta, arXiv:2607.07931](https://arxiv.org/abs/2607.07931). [OEIS A393905](https://oeis.org/A393905) tabulates small values of the two-parameter function.

## Reproducibility

**Lean 4.33.1.** The [source](SquareRoot.lean) contains eleven finite lemmas. These prove the energy estimate from incidence hypotheses, boundary and sign algebra, a completed character identity under explicit character axioms, alignment facts, short-lag inequalities and the affine comparison. The asymptotic theorems, character sum bounds and probabilistic construction are proved in the paper and remain outside the Lean development.

Run the following commands in a checkout with Lean and Lake. The dependency revision is pinned in [lakefile.toml](lakefile.toml).

~~~sh
lake update
lake exe cache get
lake build SquareRoot
lake env leanchecker --verbose SquareRoot
~~~

The original check used the same Lean version and a local Mathlib checkout with a single Lean thread. See the [axiom report](SquareRoot.log) and [kernel replay log](SquareRoot.replay).

**Finite checks.** Run the standard-library program with Python 3.10 or newer.

~~~sh
python check.py
~~~

The [recorded output](check.log) covers all 8,188 binary words of lengths 2 through 12, 324,952 completed column sums, exact cut expectations over a full ten-cycle, alignment tests and 64,548 affine sign comparisons. These tests check finite identities. They cannot certify an asymptotic statement.

**Paper.** Run `tectonic Proof.tex` to rebuild the PDF. The [SHA-256 list](SHA256SUMS) covers the files in this snapshot.
