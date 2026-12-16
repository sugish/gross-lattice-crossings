# The integral margin with a second Type II interval

This is the numerical step of the [two-interval sieve](strip-double.md).
It uses the shape of [Ford–Maynard (8.5)](https://arxiv.org/pdf/2407.14368v1)
as in the [one-interval calculation](strip-transfer.md), with new cutoffs

$$
 b=0.1537,\qquad c=(1-b)/2,\qquad q=0.3462,\qquad r=0.3781.
$$

**Claim.** After removing the three-factor region specified below, the
integral lower bound is **greater than $0.0486$**. The claim concerns
only the integral. The analytic estimates justifying the removal and
the use of the sieve are separate.

Let $D_k$ consist of vectors with $x_i>b$ and sum one. In this note
integrals use $dx_1\cdots dx_{k-1}$ with the last coordinate determined
by the sum. Define

$$
F=1-\#\{i:x_i\le1/2\}
+\#\{i<j:c<x_i+x_j<1/2\}
-\#\{i<j<l:x_i+x_j+x_l\le1/2\}.
$$

Take $d_k$ to be the integral of $-F/\prod x_i$ on the ordered part
$x_1\le\cdots\le x_k$ of $D_k$. **Only for $k=3$**, omit points satisfying

$$
x_3\le1/2,\qquad x_2\in[q,r]\ \text{or}\ x_3\in[q,r],
$$

where the first inequality applies to both alternatives. No other
savings from the second interval enter the calculation. The integral
lower bound is $1-d_3-d_4-d_5-d_6$. Indeed $k\le6$ since $b>1/7$,
and $d_2=0$ since $F$ only differs from zero on the diagonal for two
factors. The sign checks in [§3](strip-transfer.md#3-pointwise-sign-including-endpoints)
apply with this $b$. In particular $1-4b<c<1/2$.

## 1. Three factors without overlap

On the ordered simplex,
$-F=2{\bf1}_{x_3\le1/2}+{\bf1}_{x_1+x_2\le c}$.
Put $s=x_3$, $z=x_2$ and $a=1-s$. At fixed $s$ the permitted
$z$ range is $[a/2,\min(s,a-b)]$ up to endpoints. For $A<B$ in
this range the contribution before the factor $-F$ is

$$
\int_A^B\frac{dz}{sz(a-z)}
=\frac{1}{s(1-s)}\log\frac{B(a-A)}{A(a-B)}.
$$

The upper endpoint switches from $s$ to $a-b$ at $s=c$.
For $s\in[1/3,q)$ no removal is needed, and for $s\in[q,r]$
the entire slice is removed. On $r<s\le1/2$ the lower endpoint
is below $q$ and the upper endpoint exceeds $q$, since
$1/2-b=0.3463>q$. The retained intervals are $[a/2,q)$
and, when nonempty, $(r,\min(s,a-b)]$. The latter ends at
$s=1-r-b$. For the unit loss on $s\ge1-c$ all $z$ remain.

Equivalently add the following integrals with the indicated
multipliers. Each row integrates $\log R(s)/(s(1-s))$ over its
$s$ interval. The endpoints in the table do not affect the integrals.

| $s$ interval | $z$ interval | $R(s)$ | multiplier |
|---|---|---|---:|
| $[1/3,q]$ | $[a/2,s]$ | $s/(1-2s)$ | 2 |
| $[r,1/2]$ | $[a/2,q]$ | $q/(1-s-q)$ | 2 |
| $[r,c]$ | $[r,s]$ | $s(1-s-r)/(r(1-2s))$ | 2 |
| $[c,1-r-b]$ | $[r,a-b]$ | $(1-s-b)(1-s-r)/(rb)$ | 2 |
| $[1-c,1-2b]$ | $[a/2,a-b]$ | $(1-s-b)/b$ | 1 |

## 2. Four to six factors

For $k=4$ the loss almost everywhere is the number $M$ of pairs
with sum at most $c$. By symmetry each pair contributes equally
and ordering divides the full integral by $4!$. At sum $s$ the
pair contributes $2\log((s-b)/b)/s$ after integrating over the
first coordinate. With the complementary pair this gives

$$
d_4=\int_{2b}^c
\frac{\log((s-b)/b)\log((1-s-b)/b)}{s(1-s)}\,ds .
$$

For $k=5$ write $N$ for the number of pairs of sum at least $1/2$.
Then $-F=M+2N-6\ge0$. Put $u=1-5b$, $v=(1/2-3b)/u$.
Under uniform measure on the simplex, the sum of any two normalized
coordinates $(x_i-b)/u$ has density $12z(1-z)^2$ by integrating out
the remaining coordinates. The corresponding pair contributes to
$M$ for $z\le1/2$, with probability $11/16$, and to $N$ for
$z\ge1-v$, with probability at most $4v^3$. Thus the average
loss is at most $7/8+80v^3$. Use the volume $u^4/4!$ before
ordering and $\prod x_i\ge b^4(1-4b)$ by expansion in $x_i-b$.
For $k=6$ the pointwise loss is at most $25$. Hence

$$
d_5\le\frac{u^4(7/8+80v^3)}{4!\,5!\,b^4(1-4b)},\qquad
d_6\le\frac{25(1-6b)^5}{5!\,6!\,b^6}.
$$

## 3. Reproduce the rational upper sums

Run [the standard-library checker](check_strip_double.py) from this
directory with `python check_strip_double.py`. It uses 1,024 equal subintervals of
each integration interval. On $[x,y]$ put each positive numerator
factor at its endpoint maximum and each denominator factor at its
endpoint minimum. For the full denominator $s(1-s)$ take the smaller
endpoint value by concavity. For every resulting logarithm argument
$R\ge1$, set $w=(R-1)/(R+1)$ and use

$$
\log R\le 2\left(\sum_{j=0}^{10}\frac{w^{2j+1}}{2j+1}
+\frac{w^{23}}{23(1-w^2)}\right),
$$

by the geometric bound on the tail. Each integrand upper bound
is rounded up to the next multiple of $10^{-12}$. The arithmetic
uses fractions throughout and gives

$$
d_3<0.7786,\qquad d_4<0.1669,\qquad
d_5<0.005821,\qquad d_6<0.000063.
$$

These leave more than $0.0486$, as claimed. Expected output follows.

```text
d3 <= 5979066464468600749/7680000000000000000
d4 <= 85416440889423273/512000000000000000
d5 <= 1242507571184375/213489361483737984
d6 <= 22268348802372500/355964730154067414043
double-strip integral margin > 0.0486
```
