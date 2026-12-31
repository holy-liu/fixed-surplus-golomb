# An elementary proof of the profile bounds

This note supplies the finite-dimensional input to Section 3 of [Analytic formulas for the fixed-surplus Golomb constant](Dual.pdf). It gives a direct proof inside the profile problem. In particular it does not use the integer ruler asymptotic to prove the integral series for the profile value.

## Statement and scope

Use finite real sequences with zero extension on the nonnegative integers. Write

$$
R_j(f)=\sum_{i\ge0}f_i f_{i+j}, \qquad P_j(f)=\sum_{0\le i<j}f_i .
$$

For a rate $r>0$, two end sequences $f,g$ with values in $[-1,1]$, and an arbitrary finite list $v^\nu$ of unrestricted sequences, put

$$
L_j=\frac{j+P_j(f)+P_j(g)-R_j(f)-R_j(g)-\sum_\nu R_j(v^\nu)}{r}
      +r\mathbf1_{j=0}.
$$

Let $c$ be the supremum of the levels attained simultaneously at all lags $j\ge0$. Here the rate is the reciprocal of the width in [the companion paper](Limit.pdf). Define $\kappa=2c$. The Lean result [`Lag.full_series`](FullMesh.lean) is

$$
2\sup\{t:\exists\text{ a finite profile with every }L_j\ge t\}
=2Z_2+2\sum_{k\ge1}(Z_{2^{k+1}}-Z_{2^k}).
$$

The integrals $Z_m$ are defined in [Series.lean](Series.lean). The right side converges absolutely, and $0\le\kappa-2Z_{2^k}\le14/2^k$ for $k\ge1$. See [`Lag.integral_series` and `Lag.integral_tail`](Sharp.lean). There is no finite profile hypothesis left in these statements. Identifying this optimum with the coefficient of the square-root term for **integer rulers** uses a separate argument in the companion paper. That probability and limit argument is outside the scope of these Lean modules.

## 1. Compression by rotation

[Scalar.lean](Scalar.lean) proves that two real sequences of length at most $n$ can be replaced by one of that length preserving the sum of their autocorrelations at every lag. Keep the aggregate correlations fixed. The set of pairs is closed and bounded, by the lag-zero constraint. Choose a pair $x,y$ minimizing

$$
\sum_{i<n} i(x_i^2+y_i^2).
$$

Apply the same orthogonal transformation to every column $(x_i,y_i)$, so the second entry of the initial column vanishes. All correlations and the minimum are preserved. Shifting this second row left by one preserves the correlations and subtracts its full squared norm from the objective. The row must vanish. Induction gives the finite-list statement.

Replace both ends by $(f+g)/2$ and add $(f-g)/\sqrt2$ as an auxiliary row. This preserves all scores. We can therefore work with one end $x$ used twice and one auxiliary sequence $y$. Write $E_j=2R_j(x)+R_j(y)$.

The same device permits averaging any finite collection of such profiles at a common rate. Use the mean end and put the individual deviations and auxiliary rows, with the appropriate square-root weights, into a new auxiliary list. Its compression preserves the averaged energies. See [Rows.lean](Rows.lean).

## 2. Refinement and the diagonal

To multiply the rate by an integer $q\ge1$, repeat each entry $q$ times. At lag $jq+a$ with $0\le a<q$ the repeated autocorrelation is $(q-a)R_j+aR_{j+1}$. Prefix sums obey the same identity. To interpolate the special lag-zero term, add the $q$ auxiliary rows

$$
r\sqrt q\left(e_i-q^{-1}\mathbf1\right),\qquad 0\le i<q,
$$

on a block of $q$ sites. Their aggregate autocorrelation at $d$ is $r^2(q^2\mathbf1_{d=0}-(q-d)_+)$. Consequently the new scores are exactly the linear interpolation of the old ones. See [Refine.lean](Refine.lean).

Integer rates suffice for the supremum. For a real rate $r$, refine to $qr$, then increase the rate to $p=\lceil qr\rceil$. For fixed rows, $rL_j$ is nondecreasing in $r$. Hence any level $t$ gives an integer-rate level at least $tqr/p$. Let $q$ grow. See [FullMesh.lean](FullMesh.lean).

## 3. Coarsening

Suppose a profile has rate $mq$ and level $t$, with positive integers $m,q$. Delay both rows by each $a=0,\ldots,q-1$ with zero padding, and take their pointwise means. Split each smoothed row into its $q$ residue classes. Regard these row pairs as profiles at rate $m$ and average their energies as in Section 1. The output end $u$ and energy $E'$ satisfy

$$
P_j(u)=q^{-2}\sum_{b<q}P_{(jq-b)_+}(x),\qquad
E'_j=q^{-3}\sum_{a,b<q}E_{|jq+a-b|}.
$$

For $d=|jq+a-b|$ and $s=(jq-b)_+$, one has $d\le jq+q$ and $s\le d\le s+q$. In particular $P_d(x)\le P_s(x)+q$. Use

$$
E_d\le d+2P_d(x)-tmq+(mq)^2\mathbf1_{d=0}
$$

inside the average. Exactly $q$ pairs give $d=0$ when $j=0$, and none otherwise. The output score is at least $t-3/m$ at every lag. See [Coarsen.lean](Coarsen.lean).

By refining a profile at integer rate $p$ by $m$ and coarsening by $p$, the same loss bound holds for passage from any integer rate to $m$. In particular $c\le4$ by taking $m=1$ and using the diagonal constraint. The zero profile gives $c\ge0$.

## 4. Finite truncation

Fix $m\ge2$ and a nonnegative level at rate $m$, so $E_0\le m^2$. Put $h=96m^4$. Use the initial segments of lengths $0,\ldots,h-1$ as $h$ profiles, padded to length $h$. Also include as auxiliary rows all forward windows of length $h$ starting at every nonnegative site of each original sequence, using two copies for the end sequence. Scale correlations by $1/h$ and retain the mean of the initial end segments as the new end $u$. The window identity gives

$$
E'_j=(1-j/h) E_j\quad(0\le j\le h),\qquad
P_j(x)-P_j(u)\le j^2/h .
$$

Indeed each product at distance $j$ belongs to $h-j$ windows including the initial segments. The prefix bound follows because at most $j$ of the initial segments miss any given site in the first $j$ positions. Compress the auxiliary rows again.

For $j\le 8m^2$ the loss before division by $m$ is at most

$$
(2j^2+jm^2)/h\le2.
$$

At larger lags use $2P_j(u)\ge-j/2-2R_0(u)$ by completing squares and $|E'_j|\le E'_0\le m^2$. The resulting score is at least $m$, which dominates the old level. See [Windows.lean](Windows.lean).

## 5. The integral

Choose an integer-rate profile within $1/m$ of $c$. The preceding two steps cost at most $3/m+2/m$. If the target $c-6/m$ is nonpositive use zero rows instead. The lag-zero constraint bounds each auxiliary entry by $m$. Divide that row by $m$ to put it in the cube, giving the polynomials of [Series.lean](Series.lean). Conversely each point of the cube gives a profile, and the scores increase beyond lag $h$. These are exactly the two assertions in `ProfileSeries.ProfileBounds`.

The log-integral estimate on this cube costs another $1/m$. It gives $c-7/m\le Z_m\le c$. Taking dyadic differences proves absolute convergence and the stated error bound. The proof and all axiom reports are included in this repository.
