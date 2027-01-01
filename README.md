# Fixed-surplus Golomb rulers

[Thirty exact minima](Finite.md) · [Exact recurrence](Pruned.pdf) · [State lower bounds](Rectangles.pdf) · [Lean](Folded.lean) · [Python](adaptive.py) · [Time bound](Subexponential.pdf) · [All-b lower bound](Effective.pdf) · [Floor obstruction](Overlap.pdf) · [Spline obstruction](Spectra.pdf) · [Nonanalyticity](Nonanalytic.pdf) · [Upper certificates](Envelope.pdf) · [Diagonal correction](Correction.pdf) · [Fourth-root remainder](FourthRoot.pdf) · [Finite transforms](Transforms.pdf) · [Fast series in Lean](FastSeries.lean) · [Integral error](Faster.pdf) · [Proof outline](ProfileProof.md) · [Volume theorem in Lean](Volume.lean) · [Integer audit](audit.py)

[Gupta and O'Bryant, Section 7, Problem 1](https://arxiv.org/pdf/2605.14229#page=14) ask how short an integer ruler can be if it has $g+b$ marks and each positive distance occurs at most $g$ times. Let $G(g,n)$ denote the least diameter at fixed multiplicity and size. Write $D(b)=\min_{g\ge1}G(g,g+b)$.

## An exact subexponential algorithm

The [algorithm paper](Subexponential.pdf) ([LaTeX](Subexponential.tex)) gives an exact count and recovers both the minimum and a witness. Its deterministic bit bound in the **numerical parameter** $b$ is

$$
2^{O(b/\sqrt{\log^* b})}=2^{o(b)}.
$$

A second implementation uses polynomial space and subexponential time. The saving can be extremely slow to appear. This does not give a polynomial algorithm in $b$.

1. If all smaller distances pass, few distances can fail in a band. The proof bounds endpoint sums, then packs translates of the sign word.
2. Expand inclusion-exclusion from the largest band down. Each selected family has few long distances at every fixed fractional scale.
3. Order the sites using simultaneous approximation and folded digits. Every edge in a term then spans a sublinear number of positions. Count marked pairs by a dynamic program or by recursive separation.

The proof is independent of the asymptotic analysis. It is a research preprint pending independent review. [Direct tests](check_subexp.py) ([output](subexp.log)) exercise both counting procedures and the orderings. The time bound has a written proof and has not been verified end to end in Lean.

~~~sh
python check_subexp.py
python subexp.py 4
python -c "from subexp import minimum, divide; print(minimum(2, engine=divide))"
~~~

### A simpler exact formula verified in Lean

[The pruned recurrence](Pruned.pdf) ([LaTeX](Pruned.tex)) needs just one distance at a time. Count the words that fail every test in $S$ and pass all tests through distance $d$. First compute $z=C(d-1,S)$. If this vanishes, stop. Otherwise subtract $C(d-1,S\cup\{d\})$ from $z$. At $d=0$ a dynamic program merges partial words with interchangeable continuations. The same bit bound applies. [Python tests](check_adaptive.py) ([results](pruned_checks.log)) compare with enumeration, including instances with pinned bits.

~~~sh
python check_adaptive.py
python adaptive.py 4
~~~

### Which approaches require many states?

[Rectangle bounds](Rectangles.pdf) ([LaTeX](Rectangles.tex)) studies the Boolean test on a proposed set of marks. Write $N$ for the number of sites. For sufficiently large $N$ and some fixed large $C$, the results apply in the window

$$
C N^{1/4}(\log N)^{6/5}\le (\kappa/2)\sqrt N-(4b-N)\le 2C N^{1/4}(\log N)^{6/5}.
$$

* In **every fixed order**, recognizing the full family in one pass requires $2^{\Omega(N)}$ states.
* Even a cover of the accepting inputs by products across different balanced partitions needs $2^{\Omega(N/\sqrt{\log^* N})}$ products. This also gives lower bounds for syntactic read-once branching programs and decomposable negation normal forms.
* There is a set of just $O(\log N)$ distances whose terminal test is reached for every choice of pivots with the stated zero pruning. Its log cover number is of order $N/\sqrt{\log^* N}$, matching the scale of the upper bound for a terminal test.

The distinction matters for the minimum. A procedure that returns only $D(b)$ can bypass these representations and can stop before reaching the displayed window. A lower bound for computing the number $D(b)$ remains open here.

[Small example](widths.py) ([output](widths.log)). At 14 sites and $b=4$ the least possible maximum number of distinct residual functions in a layer, over all fixed orders, is 229 for the full test and 15 for forcing failures at distances 1 through 4. The example uses an exponential truth table. The asymptotic proof is separate and relies on the planting argument in Sections 8–10.

**Proof detail, 1 January 2027.** Page 11 of [FourthRoot.pdf](FourthRoot.pdf) now tracks the mean of the balanced correction beyond $B$, including the lags through $3B$. The coefficient estimate uses the same input support there. This clarifies the long-distance step without changing the theorem.

~~~sh
python widths.py
~~~

## A directly computable lower bound

[Effective lower bound](Effective.pdf) ([LaTeX](Effective.tex)) gives the following estimate for **every positive integer** $b$.

$$
D(b)+1>4b-3.099028818\sqrt b+0.1311/\sqrt b.
$$

[One integer square root](starting.py) gives the floor of the right-hand side. This is a starting diameter for the exact algorithm above. For example the lower bound at $b=46$ is 163. The test on a single finite word and all twenty short tables are proved in Lean. The continuous averaging argument uses written mathematics and [integer verification](verify_effective.py) of two spline tables ([data](effective.json), [checks](effective_tests.log)). In combination with the two-term asymptotic, this also gives $\kappa<3.099028818$ by the strict numerical slack in the last table. The best constants for the remainder and an exact rounding rule remain open here.

**Verification correction, 1 January 2027.** The initial checker stopped two cells early when integrating the positive part of a spline correlation. The [corrected code](verify_effective.py) integrates all $P$ cells for a list of $P-2$ coefficients, including the final two. It also checks the exact half-integral of a single pulse and reruns both tables. The large table's integer numerator for $E$ changes. Both stated inequalities and the starting formula hold with the same constants. See the [updated output](effective_tests.log).

~~~sh
python starting.py 46
python starting.py 4 --search
python verify_effective.py
~~~

## Analytic formulas and bounds

Write $F(b)=4b-\kappa\sqrt b$. The [overlap paper](Overlap.pdf) ([LaTeX](Overlap.tex)) proves

$$
\liminf_{b\to\infty}\sqrt b\,(D(b)+1-F(b))\ge \frac{\kappa^3}{384}>\frac{3}{40}.
$$

In particular **$D(b)\ge\lfloor F(b)\rfloor$ eventually**. The floor strictly underestimates the minimum for at least a positive constant times $\sqrt X$ values of $b\le X$ for all sufficiently large $X$. The proof also shows that all approaching profiles have the same limiting end and every minimizing density has a finite third absolute moment. The threshold for the diameter estimate is ineffective here. [Returns.lean](Returns.lean) proves the arithmetic recurrence. [Rounding.lean](Rounding.lean) derives arbitrarily large strict exceptions under the stated analytic lower estimate. The analysis and the count of distinct exceptions have written proofs.

The [fourth-root remainder paper](FourthRoot.pdf) ([LaTeX](FourthRoot.tex)) gives absolute constants $C_1,C_2$ such that for $b\ge2$,

$$
F(b)-1-C_1 b^{-1/2}\le D(b)\le F(b)+C_2 b^{1/4}(\log b)^{6/5}.
$$

The previous lower bound in this display comes from the [earlier paper](Remainder.pdf) ([LaTeX](Remainder.tex)), whose upper remainder was $O(b^{3/10}(\log b)^{4/5})$. The new construction adjusts the correlations of paired signs while preserving zero sums in each cell. The cell projection also suppresses low-frequency fluctuations. [Small matrix checks](check_projection.py) ([results](cell_tests.log)) cover the matching identities, finite boundaries and Fourier representation. The constants in this theorem have not been made explicit. The proof is mathematical and awaits independent review.

The [quadratic approximation paper](Quadratic.pdf) ([LaTeX](Quadratic.tex)) proves that the best profile value $c_m$ at fixed mesh $1/m$ satisfies $c-c_m=\Theta(m^{-2})$ for $c=\kappa/2$. The upper estimate on the error already holds for the finite problem in $64m^2$ real variables. The lower estimate applies even when arbitrarily many sites are allowed. It follows by showing every minimizing Fourier kernel has a finite, strictly positive value of $-K''(0)$. The new integral series has truncation error at most $5.1\cdot 4^{-k}$ at its $2^k$ mesh rate. The unrestricted-length inequality $c_m\ge c\sqrt{1-4/(3m^2)}$ now also has a Lean proof. The Fourier obstruction has a written proof.

[Lower-dimensional integrals](Faster.pdf) ([LaTeX](Faster.tex)) reduce the dimension to **$12m^2$**. For every $m\ge2$ and $h\ge6m^2$, the integral on the $2h$-dimensional cube satisfies

$$
0\le 2\sup\{\text{all profile levels}\}-2Z_{m,h}\le\frac{51}{10m^2}.
$$

The proof in Lean covers both the earlier schedule $h=32m^2$ and the reduced one. The absolute convergence theorem allows the width to change at each step. This is an error bound for the exact integral. It does not estimate the cost of numerical quadrature.

### A rational approximation with a bit bound

[Finite transforms](Transforms.pdf) ([LaTeX](Transforms.tex)) keep ordinary correlations for the end row and allow the auxiliary to wrap. Repeating that row many times removes the boundary error. With lengths $2m^2,4m^2$ the circular maximum $B$ satisfies

$$
0\le \kappa/2-B\le\frac{121}{27m^2}.
$$

A Fourier transform gives a convex program. For dyadic $m\ge2$, the [rational iteration](transforms.py) gives $0\le\kappa-L_m<10/m^2$. To approximate the coefficient to $s$ binary places of absolute accuracy, the bit cost is $2^{3s}s^{O(1)}$ and storage is $2^s s^{O(1)}$. The stopping time is conservative. [Direct checks](check_transforms.py) ([output](transform_checks.log)) compare the updates to unaccelerated Fourier sums and execute the full rate-two computation.

~~~sh
python check_transforms.py
python transforms.py 2
~~~

### A convergent family of finite upper bounds

[Finite upper certificates](Envelope.pdf) ([LaTeX](Envelope.tex)) use two rows of $N$ real numbers. For $\sum_i w_i=1$ with all $C_j(w)\ge0$, write $J=\sum_i w_i^2$, $\ell_j=\sum_i w_i p_{i+j}$ and

$$
B=\sum_i(i+1/2)w_i+\sum_i(p_i^2-2p_i)+2(\ell_0)_++4\sum_{j\ge1}(\ell_j)_+ .
$$

The [Lean theorem](Halves.lean) `Lag.half_product` proves $\kappa^2\le32JB$ with no sign assumption on $w_i$ and no initial pairing constraint. For the best such bound $U_N=\min\sqrt{32JB}$ the written proof gives

$$
\frac{3}{256N^2}\le U_N-\kappa\le\frac{150}{N}.
$$

Thus the certificates are complete in the limit and a certificate of any fixed length has a strict gap. At each fixed scale $m>0$ the semidefinite relaxation of $\min(mJ+2B/m)$ has a rank-one optimum. This also gives an explicit upper approximation at $m=\sqrt{(N-1)/11}$ for $N\ge64$. The compression, convergence and strictness arguments are written mathematics.

### Numerical bounds

The tightest interval here combines the two integer certificates described below. The difference between the endpoints is $0.00000090734$.

$$
3.09902703866<\kappa<3.099027946 .
$$

The [4,096-entry certificate](finer.json) has rate 294. The [Python checker](check_4096.py) computes both autocorrelations and tests every hypothesis on the rows in `Lag.Dyadic.from_corrected` from [Corrected.lean](Corrected.lean), including the strict integer inequality at each lag from 0 through 4,096 ([output](checks_4096.log)). The general implication is proved in Lean. The numerical checks on this larger input ran outside Lean. A kernel attempt at the first packed product exceeded the local memory limit.

~~~sh
python check_4096.py
~~~

The strongest lower endpoint verified end to end in Lean for the unrestricted profile supremum is $3.09902581772$.

The [lower theorem](DeepV.lean) `Lag.Deep.lower_full` uses 3,072 entries at rate 253. Its conclusion concerns the supremum over **all** finite rates and lengths. [Block size and product checks](BlockID.lean) let the kernel verify the [first row](DeepX.lean) and the auxiliary row separately. The [independent checker](verify_deep.py) matches both rows against [the data](deep.json), recalculates every autocorrelation by ordinary dot products and tests all 3,073 lags ([log](deep_checks.log)). This check needs only Python. Checking the two large Lean modules can take tens of minutes.

~~~sh
python verify_deep.py
~~~

A continuous version of the product bound in [Section 8](Envelope.pdf) gives **$\kappa<3.099027946$**. The [certificate](envelope.json) uses two quadratic splines. The [integer program](verify_envelope.py) verifies nonnegativity on 802 autocorrelation cells and controls the positive part on all 866 cells of the mixed correlation ([log](envelope_checks.log)). These numerical comparisons run outside Lean. The program also checks the underlying pulse at eighteen exact quadrature points.

~~~sh
python verify_envelope.py
~~~

The [corrected diagonal paper](Correction.pdf) ([LaTeX](Correction.tex)) uses coefficients $-1/12,7/6,-1/12$ at lags $-1,0,1$. Two four-site rows realize an exact refinement step. The gain in optimal level at rate $m$ is of order $m^{-2}$. A signed averaging row gives a new upper bound. The theorem `Lag.Narrow.full_bounds` in [Narrow.lean](Narrow.lean) establishes

$$
3.099021085<\kappa<3.099029788.
$$

The [integer data](narrow.json) and [independent Python check](verify_narrow.py) ([output](narrow_checks.log)) cover every input and every correlation. The Lean kernel checks the two inequalities by packing blocks of signed coefficients into integer products. The asymptotic size of the gain uses a written proof.

An earlier [Lean theorem](VerifiedRange.lean) establishes the following interval directly for twice the full profile supremum, with the [four integer lists](bounds.json) checked by kernel reduction.

$$
3.0989400<\kappa<3.0991266.
$$

See the [independent integer check](verify_bounds.py) and [output](bounds.log). The identification of this variational value with the square-root coefficient in the integer problem uses a written proof. The research preprints in this repository were developed with OpenAI Codex.

### Necessary conditions for an optimizing density

[Zeros and sign changes](Contact.pdf) ([LaTeX](Contact.tex)) gives the exact boundary identity $R(0)=1/4$ and locates two sign reversals of the residual. There is a **common zero of all optimizing densities** in $(1.39,3.39)$. For large $h$, a common zero lies within $h^{-1}+O(h^{-2})$ of $h$. In particular, no eventually positive or band-limited density works. The proof uses the same limiting end for every minimizing pair. The [additional integer tests](verify_switches.py) use [relaxed end rows](switches.json) and give [these bounds](switches.log). The analytic proof remains subject to review. No elementary closed form for $\kappa$ is known here.

[Common zeros in the variational problem](Oscillation.pdf) ([LaTeX](Oscillation.tex)) strengthens both zero counts. In $(0,X)$ all optimizing densities share at least $X^3/20$ distinct zeros for sufficiently large $X$. In each interval of length $L$ on the positive half-line, all residuals share at least

$$
\frac{8}{\pi^2}(L+\kappa/4)^2-\frac{11}{4}
$$

distinct zeros. The residual count allows intervals of zeros. It also bounds the number of sign changes from below when a residual is real analytic. No entire density of order below three is optimal. The proof uses joint translation estimates, including a sharp choice of test density for the second estimate. These are written proofs.

Two [further tests](verify_further.py) ([input](further.json), [output](further.log)) in the corrected diagonal paper force a negative residual in part of $(223/175,229/175)$ and a positive one in part of $(309/206,346/206)$. Every minimizing residual has five successive strict signs $+,-,+,-,+$. This conclusion uses exact Python arithmetic and a written analytic argument.

[A common measure on the zeros](Nonanalytic.pdf) ([LaTeX](Nonanalytic.tex)) strengthens the density result. The common zero set of all optimizers is uncountable in every $(h-1,h+1)$ with $h\ge2.89$. Consequently **no optimal density is real analytic even at the origin**. The proof bounds the total mass of the atoms of a limiting measure by one and gives a quantitative constraint on spectral moments. [AtomicMass.lean](AtomicMass.lean) verifies the discrete mass bound assuming the finite matrix inequality. The measure argument and regularity consequences are written proofs. These exclusions concern the shape of an optimizer. A closed form for the number $\kappa$ remains open here.

[Spectral obstructions](Spectra.pdf) ([LaTeX](Spectra.tex)) rules out a compactly supported optimizer with $k(\xi)\asymp|\xi|^{-2r}$ at infinity. For a $C^{2r-2}$ spline of degree $2r-1$ with compact support and knots on $H\mathbb Z$, write $P(\xi)=\xi^{2r}k(\xi)$. Let $2d$ be the least multiplicity of its real zeros and $s$ the number of distinct irrational phases $H\xi/(2\pi)\bmod 1$ at those zeros. Then

$$
r\ge 3d+1+\frac{3}{s+1}.
$$

This excludes all such cubic, quintic and septic splines and the even convolution powers of a centered interval density in every degree. [UniformMass.lean](UniformMass.lean) checks the moving mass lemma from its matrix assumptions. The Fourier estimates and the degree restriction have written proofs.

**Earlier work on the same question.** On 28 December 2026 Filip Majchrzak posted [Optimizing the multiplicity of a dense Golomb ruler, Theorem 1](https://doi.org/10.5281/zenodo.25709426). His preprint already gives the two-term asymptotic with remainder $o(\sqrt b)$, computability by finite semidefinite programs, and $1.54891<C<1.55162$ in the normalization $\kappa=2C$. The end decomposition and random correction on a separate interval also overlap. His paper additionally treats a prescribed limiting ratio of multiplicity to size. This reference came to our attention after the first three PDFs were posted. We make no priority claim for the two-term asymptotic or that construction. Here the quantitative remainder, smaller interval, analytic formulas and scope of formal verification should be assessed separately.

### Earlier analytic paper

**Two expressions for the constant.** Section 3 of [Analytic formulas](Dual.pdf) ([LaTeX](Dual.tex)) gives an absolutely convergent series of elementary integrals. Stopping at $2Z_{2^k}$ gives a lower approximation with error at most $14/2^k$. The dimension grows rapidly. Sections 4 and 5 give a Fourier minimization principle in which the minimum is attained. An optimizing density satisfies $K(0)=\kappa/4$ in the first normalization. An elementary closed form is still unknown here.

**Earlier remainder.** Section 6 uses scalar spectral factorization to compress the auxiliary vectors to one. This gives the earlier error estimate $O(b^{3/7}\sqrt{\log b})$. The argument uses the finite profile construction and estimates in [the companion paper](Limit.pdf).

**Volume criterion.** Section 8 defines a quartic on two real coordinates per site. A ruler of diameter at most $s$ exists exactly when the strict sublevel set has positive volume. There are also a rational polynomial moment test and a signed integral counting feasible sets. Exact integration may still cost exponential time. The algorithm above avoids high-dimensional integration.

## What Lean checks

| File | Scope |
|---|---|
| [Adaptive.lean](Adaptive.lean), [Scan.lean](Scan.lean), [Visit.lean](Visit.lean), [Folded.lean](Folded.lean) | The pruned exact count, merging of states, visited sets, explicit order and the minimum `Adaptive.optimal` for every positive surplus. The packing bound and time analysis use written proofs. |
| [Volume.lean](Volume.lean) and [Exact.lean](Exact.lean) | The exact quartic volume criterion and minimum formula for **all** positive integers $b$, from the translated ruler definition. The formal cutoff is $b^2$. |
| [Slack.lean](Slack.lean) | The profile and the cubic margin in Lemma 2 of the fourth-root paper. The sign construction uses a written proof. |
| [Period.lean](Period.lean), [Circular.lean](Circular.lean), [CircularLoss.lean](CircularLoss.lean) | Circular repetition, both comparisons with the fixed-rate optimum and the additive bound. The final arithmetic is conditional on the optimization and rounding estimates, which have written proofs. |
| [FastSeries.lean](FastSeries.lean), [FastBounds.lean](FastBounds.lean), [FastIntegral.lean](FastIntegral.lean) | `Lag.Quick.fast_series` and `Lag.Quick.tail_bound` give the full integral series with a quadratic error bound. |
| [Truncate.lean](Truncate.lean), [Prefix.lean](Prefix.lean), [Parabola.lean](Parabola.lean), [Projection.lean](Projection.lean) | The parabolic window, prefix inequality, energy product and level loss $40m^2/(3h^2)$ for all positive integer widths and rates. |
| [FullMesh.lean](FullMesh.lean), [Sharp.lean](Sharp.lean), [Series.lean](Series.lean) | The integrals in Section 3 approximate twice the supremum over all finite profiles at **arbitrary positive real rates** with error at most $14/2^k$. Their telescoping series converges absolutely to this value. |
| [Scalar.lean](Scalar.lean), [Rows.lean](Rows.lean), [Refine.lean](Refine.lean), [Coarsen.lean](Coarsen.lean), [Windows.lean](Windows.lean) | Real spectral factorization by rotation, averaging, exact refinement, coarsening and finite truncation. |
| [PartialCell.lean](PartialCell.lean), [CellSum.lean](CellSum.lean), [GridRate.lean](GridRate.lean) | The partial first-cell construction, exact cancellation at positive lags and quadratic rate bound `Lag.grid_sqrt` for unrestricted lengths. |
| [Dyadic.lean](Dyadic.lean), [Corrected.lean](Corrected.lean) | Exact correction by two short rows, passage to the endpoint and the integer lower criterion. |
| [SignedGram.lean](SignedGram.lean), [SignedBound.lean](SignedBound.lean) | Autocorrelation positivity suffices for signed averaging, including all refined rates. |
| [PowerCheck.lean](PowerCheck.lean), [Passes.lean](Passes.lean), [Blocks.lean](Blocks.lean) | All signed coefficients are uniquely determined by one integer product per pair of rows, with linear passes to test the scores. |
| [Splice.lean](Splice.lean) and [Ternary.lean](Ternary.lean) | Exchange identity and finite size bound for a collection in one rectangle, given the groups and coverage hypotheses. |
| [InnerBoundary.lean](InnerBoundary.lean) and [Reach.lean](Reach.lean) | Product inequality from a one-sided variance estimate, necessity and sufficiency of branch witnesses, and the implication from exact patterns to a terminal visit. The asymptotic construction is a written proof. |
| [Halves.lean](Halves.lean) | The signed test with a half weight at zero for all positive real scales and the product inequality after removing the scale. |
| [Narrow.lean](Narrow.lean) and its six data modules | Both sides of the earlier interval for the unrestricted profile problem. |
| [DeepV.lean](DeepV.lean), [DeepX.lean](DeepX.lean) and [BlockID.lean](BlockID.lean) | Stronger lower bound $3.09902581772$ for the same supremum. |
| [VerifiedRange.lean](VerifiedRange.lean), [ExactBounds.lean](ExactBounds.lean), [Dilation.lean](Dilation.lean), [RowDual.lean](RowDual.lean) | Both earlier numerical bounds for the unrestricted profile supremum. This includes the deduction from the integer lists, the weight inequality and the reduction to a common rate. |
| [Values.lean](Values.lean), [MoreValues.lean](MoreValues.lean) and their data | Twenty-nine exact minima between surplus 1 and 30, both bounds at 27 within one unit, and all thirty witnesses. The final exclusion at 27 is checked separately in [two programs](Finite.md). |
| [SiteGram.lean](SiteGram.lean), [SiteCost.lean](SiteCost.lean), [SiteCases.lean](SiteCases.lean) | The finite signed test from the definition of a ruler and twenty direct lower bounds for the exact diameter. |
| [Returns.lean](Returns.lean), [Rounding.lean](Rounding.lean) | `GolombReturn.batch` gives unconditional returns near squares. `GolombReturn.floor_le` and `GolombReturn.arbitrarily_large` use the lower estimate `Lower` for `Exact.diameter`. |
| [UniformMass.lean](UniformMass.lean) | `AtomMass.moving` proves the asymptotic bound for a moving family of locations under the Gram inequality and uniform decay of the positive off-diagonal parts on each fixed box. |
| [AtomicMass.lean](AtomicMass.lean) | The sum over any finite set of locations is at most one under the matrix inequality for the atomic masses. |
| [LagDual.lean](LagDual.lean) | Separation into probabilities under the convexity and cap hypotheses, positivity for auxiliary directions, the finite Fourier test and the balance identity. |
| [SignedWindows.lean](SignedWindows.lean) | The signed window energy inequality under the row and combined lag hypotheses. |
| [Knots.lean](Knots.lean) and [TwoWindows.lean](TwoWindows.lean) | Integer tests for the lower and upper bounds. These use small batches to limit peak memory. |
| [Approximation.lean](Approximation.lean) | Taper estimates and convergence assuming the companion paper's two-sided approximation estimates. |
| [Weights.lean](Weights.lean) and [SquareRoot.lean](SquareRoot.lean) | Earlier numerical certificates and finite identities. |

**Update since the paper.** The [proof outline](ProfileProof.md) explains how the Lean proof establishes both finite profile bounds directly. Thus `Lag.full_series` requires no profile approximation hypotheses. Identifying this variational value with the square-root coefficient for integer rulers still uses the written asymptotic proof in [Limit.pdf](Limit.pdf). The Fourier regularity, new remainder estimate and algorithmic time bound also rely on written proofs. Each Lean source has a corresponding .log and .replay file. The original checks used Lean 4.33.1 with one Lean thread and the pinned Mathlib revision.

## Reproduce the checks

The standard-library [auditor](audit.py) checks that the actual Lean integers agree with [profile.json](profile.json) and [pair.json](pair.json). It verifies both numerical certificates by independent integer arithmetic. See [recorded output](audit.log). Run from the repository root with Python 3.10 or newer.

~~~sh
python verify_narrow.py
python verify_further.py
python verify_switches.py
python verify_bounds.py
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
lake build Folded
lake build Reach
lake build InnerBoundary
lake build Ternary
lake env leanchecker --verbose Exact
lake env leanchecker --verbose Adaptive
lake env leanchecker --verbose Scan
lake env leanchecker --verbose Visit
lake env leanchecker --verbose Folded
lake env leanchecker --verbose Reach
lake env leanchecker --verbose InnerBoundary
lake env leanchecker --verbose Splice
lake env leanchecker --verbose Ternary
lake build FullMesh
lake env leanchecker --verbose Scalar
lake env leanchecker --verbose Rows
lake env leanchecker --verbose Windows
lake env leanchecker --verbose Refine
lake env leanchecker --verbose Coarsen
lake env leanchecker --verbose Series
lake env leanchecker --verbose Sharp
lake env leanchecker --verbose FullMesh
lake build GridRate
lake env leanchecker --verbose PartialCell
lake env leanchecker --verbose CellSum
lake env leanchecker --verbose GridRate
lake build VerifiedRange
lake env leanchecker --verbose RowDual
lake env leanchecker --verbose Dilation
lake env leanchecker --verbose ExactBounds
lake env leanchecker --verbose VerifiedRange
lake build FastSeries
lake env leanchecker --verbose Prefix
lake env leanchecker --verbose Projection
lake env leanchecker --verbose Parabola
lake env leanchecker --verbose Truncate
lake env leanchecker --verbose FastIntegral
lake env leanchecker --verbose FastBounds
lake env leanchecker --verbose FastSeries
lake build Slack
lake env leanchecker --verbose Slack
lake build CircularLoss
lake env leanchecker --verbose Period
lake env leanchecker --verbose Circular
lake env leanchecker --verbose CircularLoss
lake build Narrow
lake build DeepV
lake env leanchecker --verbose SignedGram
lake env leanchecker --verbose SignedBound
lake build Halves
lake env leanchecker --verbose Halves
lake env leanchecker --verbose PowerCheck
lake env leanchecker --verbose Passes
lake env leanchecker --verbose Blocks
lake env leanchecker --verbose Dyadic
lake env leanchecker --verbose Corrected
lake env leanchecker --verbose NarrowX
lake env leanchecker --verbose NarrowV
lake env leanchecker --verbose DataW
lake env leanchecker --verbose NarrowW
lake env leanchecker --verbose DataP
lake env leanchecker --verbose NarrowP
lake env leanchecker --verbose Narrow
lake env leanchecker --verbose BlockID
lake env leanchecker --verbose DeepX
lake env leanchecker --verbose DeepV
lake build SiteCases
lake env leanchecker --verbose SiteGram
lake env leanchecker --verbose SiteCost
lake env leanchecker --verbose SiteCases
lake build MoreValues
lake env leanchecker --verbose SiteNext
lake env leanchecker --verbose Witness
lake env leanchecker --verbose Seven
lake env leanchecker --verbose Values
lake env leanchecker --verbose MoreMarks
lake env leanchecker --verbose MoreValues
lake build Rounding
lake env leanchecker --verbose Returns
lake env leanchecker --verbose Rounding
lake build UniformMass
lake env leanchecker --verbose AtomicMass
lake env leanchecker --verbose UniformMass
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

[The finite proof and complete table](Finite.md) give $D(b)$ for **every surplus through 30**. Here are the values in order.

~~~text
 b       D(b)
 1–10    1   3   6   9  13  16  20  23  26  30
11–20   33  37  40  44  48  51  55  58  62  66
21–30   69  73  77  80  84  88  92  95  99 103
~~~

All thirty constructions and 29 matching lower bounds have Lean proofs. For $D(27)=92$, Lean proves $91\le D(27)\le92$. The last exclusion uses overlapping halves in [Python](verify_finite.py) and a separate one-ended [C search](twentyseven.c). [Seven.lean](Seven.lean) gives a fully formal weighted exclusion at surplus seven.

~~~sh
python verify_finite.py
clang -O3 -mpopcnt -o twentyseven twentyseven.c
./twentyseven
~~~

The [C search](spans.c) records every new surplus through 38 sites. Site zero is the low bit of each mask in the [run log](spans.log). The table is included without a priority claim. [OEIS A393905](https://oeis.org/A393905) lists small examples with multiplicity prescribed.

~~~sh
clang -O3 -mpopcnt spans.c -o spans
./spans 38
~~~

## Files from previous stages

- [Companion paper](Limit.pdf) and [source](Limit.tex) establish the finite profile estimates and limiting constant. Its earlier numerical bounds can be checked with [certify.py](certify.py).
- [First note](Proof.pdf) and [source](Proof.tex) use a different construction for the order of the correction. Its [finite tests](check.py) are retained.

Build any paper with Tectonic on its LaTeX source. [SHA256SUMS](SHA256SUMS) covers this snapshot.
