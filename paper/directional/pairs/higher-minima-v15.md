# Alternating polynomials for successive minima below unit radius

Let $L$ be a covolume-one lattice in $\mathbb R^d$, sampled from Haar
probability on $\mathrm{SL}_d(\mathbb R)/\mathrm{SL}_d(\mathbb Z)$.
Write $\lambda_j$ for the Euclidean **length** of the $j$-th successive
minimum and $\kappa_d$ for the volume of the unit ball.

**Theorem.** For $d\ge2$, $1\le j<d$ and $0\le t\le1$,
$$
 \Pr(\lambda_j\le t)=
 \sum_{\ell=j}^{d-1}(-1)^{\ell-j} b_{d,j,\ell}\,t^{d\ell},
 \qquad b_{d,j,\ell}>0.                                      \tag{1}
$$
In particular every displayed power occurs. For $j=1$,
$b_{d,1,1}=\kappa_d/(2\zeta(d))$, and for $d\ge3$,
$$
 b_{d,1,2}=\frac{\kappa_d\kappa_{d-1}}{8\zeta(d)\zeta(d-1)}
                  \int_{-1/2}^{1/2}(1-v^2)^{(d-1)/2}\,dv.    \tag{2}
$$

## 1. The cumulative signs

For $0<t<1$ the short vectors in $L\cap\overline B_t$ have rank at
most $d-1$ by the determinant bound. Their subset spans form a finite
poset, with join given by the sum of subspaces. Write $\mu(U,W)$ for
the signed count of strict chains from $U$ to $W$, where each
inclusion contributes a factor $-1$. This is the Möbius function.

Use the [rank polynomial and flag integral, §7](higher-plane-v15.md#7-which-lower-dimensional-configurations-compete).
For each dimension list ending at rank $\ell<d$, the expected chain
count is finite and proportional to $t^{d\ell}$. The same argument
works in dimension two, where only single lines occur. Summing signed
chains over all terminal spaces cancels each chain that starts below
the largest space by appending or removing that largest space. Since
$\lambda_j\le t$ means rank at least $j$, summing over starting ranks
at least $j$ groups the coefficient at rank $\ell$ as
$$
 (-1)^{\ell-j} b_{d,j,\ell}\,t^{d\ell}
     =\mathbb E\sum_{\dim W=\ell} C_j(W),\qquad
 C_j(W)=\sum_{\substack{U\le W\\\dim U\ge j}}\mu(U,W).
$$
Here $W$ ranges over generated spaces. The signs of the individual
Möbius values alternate as the starting rank varies. We need to
control their sum.

Fix $W$ and a generating line $e$ in it. The interval $[e,W]$ is
the span poset of the nonzero images of the generators in $W/e$.
Separating the terms with $U\supseteq e$ gives
$$
 C_j(W)=C_{j-1}(W/e)
      -\sum_{\substack{H<W,\ \dim H=\ell-1\\e\not\subseteq H}} C_j(H).
                                                                  \tag{3}
$$
Indeed, when $e\not\subseteq U$,
$\sum_{U\le X\le W,\ X+e=W}\mu(U,X)=0$ by Weisner's identity
in the interval $[U,W]$ with the element $U+e>U$.
To verify it, replace the condition $X+e=W$ by its indicator
$\sum_{X+e\le Y\le W}\mu(Y,W)$ and sum over $X$ first. Each inner
sum vanishes since $Y\ge U+e>U$. Besides $W$, the only possible
$X$ are precisely the hyperplanes in (3) containing $U$.

Now $C_\ell(W)=1$ and $C_0(W)=0$ for $\ell>0$. For $1\le j<\ell$
there is at least one hyperplane in (3), obtained by extending $e$
to a basis from the generating lines and omitting $e$. Induction on
$\ell$ shows that the second term, with its minus sign, has strict
sign $(-1)^{\ell-j}$, and the first has the same sign or is zero.
The expected number of terminal spaces of each rank $\ell<d$ is
positive by the single-space integral. This proves the strict signs
in (1). The endpoint $t=0$ is immediate. At $t=1$ the probability of
a vector on the sphere is zero by Siegel's formula, so continuity
from the left suffices.

## 2. The first correction

The rank-one term counts primitive lines with both signs identified.
For a generated plane $W$ let $n(W)$ count its short primitive lines.
Then $C_1(W)=1-n(W)$. The following count computes the expectation of
$\sum_W(n(W)-1)$.

For $d\ge3$ count ordered primitive two-frames $(v,w)$, meaning
bases of $L\cap\operatorname{span}(v,w)$, subject to
$$
 0<|v|\le t,\qquad |w|<|v|,\qquad
 -\tfrac12\le\langle w,v\rangle/|v|^2<\tfrac12.
$$
Each plane contributes four frames per short line other than its
shortest, outside a null set. Indeed fix a primitive generator $v$
of such a line. The quotient $(L\cap W)/\mathbb Z v$ has two
generators, each with a unique reduced lift in the indicated
half-open strip. Write a shorter independent vector modulo $\mathbb Z v$
as $k$ times a quotient generator. If $|k|=1$, reduction can only
decrease its length or leave it unchanged. If $|k|\ge2$, the
generator has perpendicular length less than $|v|/2$, so its reduced
lift has length at most $|v|/\sqrt2$. Both orientations of $v$ and
both quotient generators are counted. Conversely every such frame
specifies a nonminimal short line in its saturated plane. Ties for
the shortest line have measure zero. Indeed, the same reduction with
weak inequalities gives $|k|=1$ for two independent shortest vectors,
so they form a primitive frame. Equal lengths cut out a null set in
the primitive-frame integral.

Apply [Strömbergsson–Södergren, Theorem 2.5, (2.7)](https://arxiv.org/pdf/2211.05454#page=7).
For $|v|=s$, the section at coordinate $sh$ along the unit direction
of $v$ has volume $\kappa_{d-1}s^{d-1}(1-h^2)^{(d-1)/2}$. Thus
$$
 b_{d,1,2}t^{2d}
 =\frac{d\kappa_d\kappa_{d-1}}{4\zeta(d)\zeta(d-1)}
   \int_0^t s^{2d-1}\,ds
   \int_{-1/2}^{1/2}(1-h^2)^{(d-1)/2}\,dh,
$$
which gives (2).

## 3. Dimensions two through four

Write $F_j(t)=\Pr(\lambda_j\le t)$ on $[0,1]$.

* **Dimension two.** $F_1(t)=3t^2/\pi$.
* **Dimension three.** The integral in (2) is $11/12$. Together with
  the [two-minima formula](three-minima.md#1-the-exact-region) this gives
  $F_1(t)=(2\pi t^3/3-11t^6/12)/\zeta(3)$ and
  $F_2(t)=t^6/(2\zeta(3))$.
* **Dimension four.** The integral in (2) is $\pi/8+9\sqrt3/32$.
  For strictly positive constants $A,B,C,D$ supplied by the flag integrals,
  $F_1(t)=45t^4/(2\pi^2)-b_{4,1,2}t^8+At^{12}$,
  $F_2(t)=Bt^8-Ct^{12}$ and $F_3(t)=Dt^{12}$.

## 4. Relation to earlier results

[Xing, Theorem 2.13](https://arxiv.org/pdf/2212.14373#page=18) gives
two-sided bounds of order $t^{dj}$ for small $t$.
[Kim, Theorem 5](https://arxiv.org/pdf/2005.10874#page=3) averages flags
subject to covolume bounds. Here a generated space must contain
independent short vectors at each prescribed rank. The primitive-frame
formula supplies the integration step. [Stanley, Theorems 3.9 and
3.10](https://www.cis.upenn.edu/~cis6100/sp06stanley.pdf#page=41)
gives Weisner's identity and the interval sign rule. Equation (3)
explains why strict alternation survives summation over starting
ranks. These comparisons make no priority claim. The result concerns
Haar lattices and is a paper proof.
