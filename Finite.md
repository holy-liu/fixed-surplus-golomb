# Thirty exact minimum diameters

**holy-liu** · 1 January 2027 · Developed with OpenAI Codex

For a finite set $A$ of integer marks let $r_A(d)$ count pairs at positive distance $d$. Define $u_A(d)=|A|-r_A(d)$. The question of [Gupta and O'Bryant, Section 7, Problem 1](https://arxiv.org/pdf/2605.14229#page=14) leads to

$$
D(b)=\min\{\max A-\min A:\quad |A|>b,\quad u_A(d)\ge b\ \text{for all integers }d>0\}.
$$

The multiplicity $g=|A|-b$ can vary. Here are exact values for $1\le b\le30$. The last two columns describe one minimizing ruler. No uniqueness or priority claim is intended.

| Surplus $b$ | Diameter $D(b)$ | Maximum allowed multiplicity $g$ in this witness | Marks |
|--:|--:|--:|--:|
| 1 | 1 | 1 | 2 |
| 2 | 3 | 1 | 3 |
| 3 | 6 | 2 | 5 |
| 4 | 9 | 2 | 6 |
| 5 | 13 | 4 | 9 |
| 6 | 16 | 4 | 10 |
| 7 | 20 | 4 | 11 |
| 8 | 23 | 6 | 14 |
| 9 | 26 | 6 | 15 |
| 10 | 30 | 8 | 18 |
| 11 | 33 | 8 | 19 |
| 12 | 37 | 9 | 21 |
| 13 | 40 | 10 | 23 |
| 14 | 44 | 11 | 25 |
| 15 | 48 | 12 | 27 |
| 16 | 51 | 12 | 28 |
| 17 | 55 | 12 | 29 |
| 18 | 58 | 14 | 32 |
| 19 | 62 | 15 | 34 |
| 20 | 66 | 17 | 37 |
| 21 | 69 | 17 | 38 |
| 22 | 73 | 18 | 40 |
| 23 | 77 | 20 | 43 |
| 24 | 80 | 19 | 43 |
| 25 | 84 | 21 | 46 |
| 26 | 88 | 22 | 48 |
| 27 | 92 | 23 | 50 |
| 28 | 95 | 23 | 51 |
| 29 | 99 | 24 | 53 |
| 30 | 103 | 26 | 56 |

## What certifies the table

* [Witness.lean](Witness.lean) and [MoreMarks.lean](MoreMarks.lean) give explicit mark lists. The checker verifies that the marks are distinct and in range. A binary mask covering the list supplies an upper bound on each distance count. The separate [Python check](verify_finite.py) counts the pairs directly.
* [Values.lean](Values.lean) and [MoreValues.lean](MoreValues.lean) prove **29 exact answers** from the integer definition. They use [finite signed bounds](SiteGram.lean), [integer tests](SiteCost.lean), the data in [SiteCases.lean](SiteCases.lean) and [SiteNext.lean](SiteNext.lean), and the separate argument at seven below. The Lean conclusion at $b=27$ is the interval $91\le D(27)\le92$.
* At $b=27$ two finite computations below exclude 91. This last exclusion is a computer-assisted proof outside Lean. The conclusion for the thirty values is independent of every asymptotic estimate.

## A weighted upper bound on feasible scores

Let a word of $N$ bits represent sites $0,\ldots,N-1$. For nonnegative integer weights $w_1,\ldots,w_h$ set

$$
P(A)=\sum_{j=1}^h w_j u_A(j),\qquad
T=b\sum_{j=1}^h w_j.
$$

Every feasible word has $P(A)\ge T$. Appending a zero adds nothing. Appending a one at site $i$ adds $w_j$ exactly when $i-j$ is unmarked, with sites outside the word taken as zeros. In the state $s$ of the previous $h$ bits, bit zero is the most recent bit. Write $q(s)$ for the gain from a one and $f(s)=2s\bmod 2^h$. The maximum additional score in $k$ sites obeys

$$
M_0(s)=0,\qquad
M_k(s)=\max\{M_{k-1}(f(s)),\ q(s)+M_{k-1}(f(s)+1)\}.
$$

When a site is forced to be marked, retain just the second term. Both endpoints may be required in testing existence. Adding a missing extreme site raises the cardinality by one and creates at most one new pair of any specified distance. This preserves every inequality. Alternatively a word with a missing endpoint would give a strictly shorter ruler.

The table takes $O(N2^h)$ integer operations. For any score upper bound $U$, feasibility forces

$$
0\le u_A(j)-b\le\left\lfloor\frac{U-T}{w_j}\right\rfloor\qquad (w_j>0).
$$

In particular the test can force several **exact** pair counts at once. The amount of enumeration left over depends on the instance. For a general worst-case guarantee see the [separate subexponential algorithm](Subexponential.pdf).

## The exception at seven

On 20 sites take $(153,119,81,56,33,17,6)$. Even with both endpoints free the maximum is 3254, below $7\cdot465=3255$. [Seven.lean](Seven.lean) stores the 128 states of each row in twelve-bit fields. It checks the Bellman inequalities in the reverse direction of reading the word and proves $19<D(7)$. The explicit 11-mark ruler has diameter 20.

## The exception at twenty-seven

On 92 sites take the weights

~~~text
950000 897814 822327 728398 624670 522294 421850 331697
250100 180975 122259 77786 42906 20488 5124
~~~

Here $T=161964576$, $U=162007203$ and $U-T=42627$. All of the first thirteen weights exceed the margin. Thus $u_A(j)=27$ for $1\le j\le13$ in a feasible word.

### Check using overlapping halves

Split the sites into successive pieces of sizes 38, 15 and 39. Let $C$ denote the central word, and $X,Y$ the left and right halves, **both including $C$**. For every $1\le j\le15$,

$$
u_A(j)=u_X(j)+u_Y(j)-u_C(j).
$$

Indeed, the outer pieces are separated by at least 16, and contributions counted twice are exactly the ones internal to $C$. Each half may be extended from the center outwards, since $u$ is invariant under reversing a word.

For fixed $C$, let $a$ and $b'$ be the best additional scores in the two halves, forcing the two exterior endpoints. Only 1009 centers have

$$
t=P(C)+a+b'-T\ge0.
$$

Enumerate half extensions whose loss from their respective optimum is at most $t$. At a partial extension the exact remaining maximum gives a valid pruning test. There are 306501 left extensions and 372385 right extensions across these centers.

For the left half retain the vector $(u_X(j)-u_C(j))_{1\le j\le9}$ and for the right half $(u_Y(j))_{1\le j\le9}$. In each class retain the least loss. A feasible pair must have complementary vectors summing to $(27,\ldots,27)$ **and** the two losses together must not exceed $t$. The [Python verification](verify_finite.py) finds no such pair ([log](finite_checks.log)). It stores $t$ minus each loss, so it compares the sum of those stored values with $t$.

### Independent check from one end

[twentyseven.c](twentyseven.c) uses no join or exact-count filter. Starting at one end it discards precisely those subtrees where the current score plus the largest attainable remaining score is too small. Of the $2^{90}$ endpoint-pinned words, 8247980 reach the threshold. Checking their actual distance counts finds zero feasible rulers ([log](twentyseven.log)). All scores are at most $92\sum w_j<2^{32}$. A 128-bit word suffices.

Together with the exhibited 50-mark ruler on 93 sites this gives **$D(27)=92$**. For example the all-surplus [square-root lower bound](Effective.pdf) starts at diameter 91 here.

## Reproduction

Use Python 3.10 or later with assertions enabled and a compiler that supports unsigned 128-bit integers. The popcount flag is optional on platforms with a suitable compiler runtime.

~~~sh
python verify_finite.py
clang -O3 -mpopcnt -o twentyseven twentyseven.c
./twentyseven
lake build MoreValues
~~~

The [repository guide](README.md) gives the replay commands.
