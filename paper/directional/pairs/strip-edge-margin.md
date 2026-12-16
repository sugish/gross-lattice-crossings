# A rational integral bound at the two-interval edge

Take

$$
\gamma=23/40,\quad \theta=\nu=3/40,\quad b=\theta+\nu=3/20,\quad
c=(1-b)/2=17/40,\quad I=[q,r]=[7/20,3/8].
$$

**Integral claim.** With the weight below, recovering the listed
three- and four-factor terms leaves a lower sieve integral exceeding
**0.0156**. The calculation is independent of any Type I or II proof.
For $t<7/40$ the intended Type II parameters satisfy
$4t-5/8<\theta$, $b<1/2-2t$, $2t<q$ and $r<(2-5t)/3$.
An application also needs Type I through $\gamma$, control of
repeated large prime factors, the comparison law and the actual
bilinear cancellations. In particular the inequality
$\gamma<1-5t/2$ alone does not cover the entire range.

## 1. Regions and weight

Use the definitions of [Ford–Maynard, (7.1)](https://arxiv.org/pdf/2407.14368v1).
In the fundamental region $\mathcal R$ each coordinate lies in
$(0,1-\gamma)$, their sum is one and proper subsums avoid
$[\theta,b]$. The vector of three equal coordinates belongs to
$\mathcal R$. Each small coordinate is below $\theta$, every other
one exceeds $b$, and their small part together has mass below
$\theta$. Otherwise a first partial sum of small coordinates
reaching $\theta$ would be below $2\theta=b$.

A coagulation partitions a vector into nonempty blocks and records
their sums. Every block of mass at least $\nu=\theta$ contains a
large coordinate. Thus $\mathcal H$, the coagulations with at least
two coordinates all at least $\nu$, consists exactly of the regions

$$
D_k=\{\mathbf x:\ x_i>b,\ \sum_i x_i=1\},\qquad 2\le k\le6.
$$

For the reverse inclusion split each coordinate at least $1-\gamma=c$
into equal halves. Each half exceeds $b$ since $c/2>b$, and is
**strictly below** $c$ since there is at least one other coordinate
above $b$. The resulting fragmentation is in $\mathcal R$.
The mass of additional blocks smaller than $\nu$ is bounded by
$\theta$, so FM's $\psi\le\theta$ on the set $\mathcal Z$ of
subvectors of coagulations. Thus a subvector in $\mathcal Z$ whose
coordinates are all at least $\nu$ and whose sum is at most $1/2$
belongs to $\mathcal G_1$, using $1/2+\theta=\gamma$.

On these subvectors take the weight in the shape of FM (8.5).
Set $g(\varnothing)=1$, take $-1$ on singles and triples, and
$1$ on pairs with sum strictly between $c$ and $1/2$. Set $g=0$
elsewhere. The convolution $F=\mathbf1\star g$ on $D_k$ is

$$
 1-\#\{i:x_i\le1/2\}
 +\#\{i<j:c<x_i+x_j<1/2\}
 -\#\{i<j<l:x_i+x_j+x_l\le1/2\}.
$$

For each $k$ let $d_k$ denote the integral of the residual loss
described below over the increasingly ordered part of $D_k$ against
$dx_1\cdots dx_{k-1}/\prod_i x_i$, with $x_k=1-\sum_{i<k}x_i$.
The loss starts at $-F$ and we subtract only the specified terms
that admit a split into factors with one side of log size in $I$.
For $k=2$ the loss is zero except on the diagonal, hence $d_2=0$.

## 2. Three factors

For $x_1\le x_2\le x_3$ we have
$$
-F=2{\bf1}_{x_3\le1/2}+{\bf1}_{x_1+x_2\le c}.
$$
Recover the first term when $x_2$ or $x_3$ is in $I$, with priority
to $x_3$ if both qualify. Recover the second term when $x_1+x_2$
is in $I$. These two cases are disjoint since $c<1/2$.

For the first term set $s=x_3$, $a=1-s$, $z=x_2$. The full slice
is $a/2\le z\le\min(s,a-b)$ up to endpoints. On $[1/3,q)$ retain
the full slice. For $s\in I$ retain nothing. For $r<s\le1/2$ the
lower endpoint is below $q$ and the upper endpoint is at least $q$,
with equality possible at $s=1/2$. Retain $z<q$ and $z>r$.
The upper endpoint switches at $s=c$ and reaches $r$ at $1-r-b$.
Integration on $A<z<B$ gives
$$
 \int_A^B\frac{dz}{s z(a-z)}
 =\frac{\log(B(a-A)/(A(a-B)))}{s(1-s)}.
$$
The first term thus contributes twice the sum of the following
integrals of $\log R(s)/(s(1-s))$.

| $s$ interval | $z$ interval | $R(s)$ |
|---|---|---|
| $[1/3,q]$ | $[a/2,s]$ | $s/(1-2s)$ |
| $[r,1/2]$ | $[a/2,q]$ | $q/(1-s-q)$ |
| $[r,c]$ | $[r,s]$ | $s(1-s-r)/(r(1-2s))$ |
| $[c,1-r-b]$ | $[r,a-b]$ | $(1-s-b)(1-s-r)/(rb)$ |

For the second term put $s=x_1+x_2$. Here $x_3=1-s>1/2$, so
$x_1\le x_2$ is the only ordering restriction left. Integrating
$x_1$ from $b$ to $s/2$ gives the additional contribution

$$
 \int_{[2b,c]\setminus I}\frac{\log((s-b)/b)}{s(1-s)}\,ds.
$$

Endpoint conventions in the integrals have no effect on their values.

## 3. Four factors and disjoint recovery

Let $M$ count pairs of sum at most $c$. A singleton and its
complementary triple together contribute $-1$ to $F$, or $-2$
at equality with $1/2$. Each of the three complementary pair
partitions contributes one positive term unless its smaller sum
is at most $c$ or both sums are $1/2$. Consequently, including faces,

$$
 -F=M+\#\{i:x_i=1/2\}
       +\tfrac12\#\{i<j:x_i+x_j=1/2\}.
$$

For **each term of $M$** take its pair sum $s$ and write $y_1,y_2$
for the remaining coordinates. Recover that term if $s\in I$.
Otherwise recover it if $y_1$ or $y_2$ is in $I$. The latter
alternatives cannot overlap, since
$$
 y_1+y_2=1-s<1-2b=2q.
$$
The sum $s$ tests a product of two primes and each $y_i$ tests one
prime. A tuple can contribute several terms to $M$, each of which
is treated separately once. This keeps the residual nonnegative
even on the faces, whose integrals are zero.

After summing over pairs the loss is symmetric. Integrate over the
whole simplex and multiply the integral for one fixed pair by
$6/4!=1/4$. The integral over that pair at sum $s$ is
$2\log((s-b)/b)/s$. For $a=1-s$, the complementary pair has
$b<y_1<a-b$, with $a-b\ge c>r$. The two cuts remove the disjoint
intervals $[q,r]$ and $[a-r,a-q]$. The complementary integral is

$$
 \frac{2}{a}\log\frac{a-b}{b}
 -2\int_q^r\frac{dy}{y(a-y)}
 =\frac{2}{a}\log\frac{q(a-b)(a-r)}{br(a-q)}.
$$

This proves the one-dimensional formula
$$
 d_4=\int_{[2b,c]\setminus I}
 \frac{\log((s-b)/b)}{s(1-s)}
 \log\frac{q(1-s-b)(1-s-r)}{br(1-s-q)}\,ds .
$$

## 4. Five and six factors

Use the full losses here. For $k=5$, with $M$ defined as above and
$N$ counting pairs of sum at least $1/2$, one has $-F=M+2N-6$
since $1-4b<1/2$. For ordered coordinates either $x_2+x_5\le c$
or $x_3+x_4\le c$ because their sum is $1-x_1<2c$. Thus $M\ge6$.
Put $u=1-5b$ and $v=(1/2-3b)/u$. Under uniform measure on the
simplex the sum of any two normalized coordinates $(x_i-b)/u$
has density $12z(1-z)^2$ by slicing. Hence a pair contributes to
$M$ with probability $11/16$ (integrate to $1/2$) and to $N$
with probability at most $4v^3$ (integrate from $1-v$).
The mean loss is at most $7/8+80v^3$. Use volume $u^4/4!$ and
$\prod x_i\ge b^4(1-4b)$ by expanding in $x_i-b$.
For $k=6$ all pairs have sum below $c$ and the loss is at most 25.
We obtain
$$
 d_5\le\frac{u^4(7/8+80v^3)}{4!\,5!\,b^4(1-4b)},\qquad
 d_6\le\frac{25(1-6b)^5}{5!\,6!\,b^6}.
$$

## 5. Rational verification

Run [the checker](check_strip_edge.py) with `python -B check_strip_edge.py`.
It divides each integration interval into 1,024 equal cells.
Each positive factor in a logarithm argument is bounded above
in the numerator and below in the denominator by its endpoint
extremum. The concave denominator $s(1-s)$ uses its endpoint
minimum. Every logarithm argument $R$ is at least one, and with
$z=(R-1)/(R+1)$ we have
$$
 \log R\le2\left(\sum_{j=0}^{10}\frac{z^{2j+1}}{2j+1}
 +\frac{z^{23}}{23(1-z^2)}\right)
$$
by bounding the remaining series geometrically. The integrand
upper bounds are rounded up to multiples of $10^{-12}$ before
summation. The checker verifies
$$
 d_3<0.83945,\quad d_4<0.1345,\quad
 d_5<0.01015,\quad d_6<0.000255,\qquad
 1-\sum_{k=3}^6 d_k>0.0156.
$$

Expected output follows.

```text
d3 <= 51575406039830341/61440000000000000
d4 <= 688593782472819/5120000000000000
d5 <= 2525/248832
d6 <= 5/19683
edge integral margin > 0.0156
```
