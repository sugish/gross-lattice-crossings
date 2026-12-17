# A sparse large-conductor estimate on both factors

In the [large-conductor projection](strip-balanced-characters.md#5-a-test-using-only-congruences),
first [discard the rows with a prime cube dividing the modulus](strip-cubefree.md).
In each retained row select **any** set $\mathcal E_r$ of at most $S$
characters modulo $q=q(r)$ with $g=\operatorname{cond}(\chi^2)>P^{0.3745}$.
Multiply these characters' contributions by arbitrary complex scalars of
modulus at most one. Write $W^{\mathcal E}_n$ for the resulting part of
$W^{\rm high}_n$.

The combined result in [Section 4](#4-grouping-by-the-size-of-the-input-sum)
permits $S=P^{0.1252}$ in the one-sided test and $S=P^{0.1664}$
near equal factors. First we give a bound without grouping.

**Proposition.** Put $P^{0.3754}\le U\le\sqrt{2P}$, $V=P/U$,
$T=P^{0.250125}$, $X=U/T$, $Y=V/T$. Then for
$|\alpha_u|,|\beta_v|\le P^{o(1)}$ we have
$$
 \frac1P\left|\sum_{U\le u<2U}\sum_v\alpha_u\beta_v W^{\mathcal E}_{uv}\right|
 \ll P^{-0.020675+o(1)}
   \sqrt{(1+S/\sqrt X)(1+S/\sqrt Y)} .                         \tag{1}
$$
This saves a power for $S=P^{0.1039}$ throughout the balanced range
and for $S=P^{0.1455}$ at $U\asymp\sqrt P$. In particular, one can
drop any such selection of $P^{0.104}$ characters per retained row
from $F_{\rm high}$ at cost $o(B_P)$, by the same dyadic decomposition
and interchange of factors as in the linked projection, since its
smaller factor exceeds $P^{0.3759}$. Choose
conjugation-invariant sets to keep a real-valued sum. The remaining
sum over characters is still open.

## 1. A smooth Burgess shift

Use $H=P^{0.249875}$ and the [weights](strip-balanced-characters.md#1-a-projection-identity)
$$
 D_\chi(s)=\sum_j V_{r,j}(s)\overline{\chi(-4j^2)} .
$$
For each fixed $k\ge0$ we claim that uniformly in $s$,
$$
  |D_\chi^{(k)}(s)|\ll_k H P^{-0.0208+o(1)} .                 \tag{2}
$$
Set $B=\lfloor P^{1/12}\rfloor$, $A=\lfloor H/B\rfloor$,
so that $AB\le H$. As in the
[mixed character estimate](strip-character-order.md#1-a-mixed-short-sum),
write $\psi$ for the primitive inducer of $\overline{\chi^2}$,
remove extra coprimality conditions by inclusion-exclusion $j=dm$,
and expand $C_r(dm)$ into additive characters at cost $O(\log r)$.
Here $(d,g)=1$ and $d\mid q$. Each sum has the form
$$
  \sum_m\psi(m)e(\alpha m)F(dm/H)
$$
where $e(t)=\exp(2\pi i t)$ and $F$ is smooth of uniformly bounded
derivatives supported in $(4,5)$. The bounds include the fixed
$s$ derivatives. For every $1\le a\le A$ coprime to $g$ and
$1\le b\le B$, change variables to $n=m+ab$. All contributing
$n$ are in $[1,6H]$. On this common interval insert the ordinary
Fourier inversion of $F$ and average in $a,b$. The $L^1$ norm of
$\widehat F$ is bounded. Each added frequency merely changes $\alpha$
to another real number. Thus the shift has no endpoint error even
when $H/d\ll AB$.

For fixed $a,n$ the sum over $b$ after inversion is bounded by
$$
  S(z)=\sup_{\lambda\in\mathbb R}
       \left|\sum_{b=1}^B\psi(z-b)e(\lambda b)\right|,
   \qquad z=n\bar a\bmod g.
$$
We sharpen the [eighth moment (2)](strip-character-order.md#small-cubefull-part)
by retaining orthogonality at the additive frequencies. We claim
$$
 \sum_{z\bmod g} S(z)^8\ll P^{o(1)} (gB^5+\sqrt g\,B^8).
$$
Expand $e(\lambda b)$ on the grid of $B$ frequencies at coefficient
$1$-norm cost $O(\log B)$, then bound the maximum eighth power by
the sum. Expanding and summing over the grid first costs a factor $B$
and restricts the eight shifts to
$$
    \sum_{j=1}^8 \epsilon_j b_j\equiv0\bmod B,\qquad
    \epsilon_1=\cdots=\epsilon_4=1,\quad
    \epsilon_5=\cdots=\epsilon_8=-1 .
$$
Tuples with no singleton cost $O(gB^5)$ by counting at most four
distinct entries. For any singleton $b_i$ put
$D_i=\prod_{j\ne i}|b_j-b_i|$. The complete correlation over $z$
costs $\ll P^{o(1)}\sqrt{g(g,D_i)}$.

Here are the local details of this last bound. At $p\parallel g$
use the multiplicative Weil bound if $p\nmid D_i$ (the singleton
has exponent $1$ or $-1$), and the trivial bound otherwise.
At $p^2\parallel g$ let $\psi_p$ be the primitive local factor, so
$\psi_p(1+pu)=e_p(\lambda_p u)$ for some unit $\lambda_p$.
Write $z=x+py$ and omit $x$ hitting any shift modulo $p$.
Summation over $y$ gives zero unless
$\sum_j\epsilon_j/(x-b_j)=0\bmod p$. If this rational function
is nonzero, there are at most seven solutions and the complete
bound is $O(p)$. In particular this applies if $p\nmid D_i$.
When $p^2\mid D_i$ the trivial bound suffices.

It remains to treat $p\parallel D_i$ when the rational function
vanishes identically. Since $p>8$ by roughness, the signs in each
residue class of shifts sum to zero as integers. Write $b_j=t_j+p h_j$
with $0\le t_j<p$. On the allowed $x$ the character product is now
$$
     e_p\left(-\lambda_p\sum_j\frac{\epsilon_j h_j}{x-t_j}\right).
$$
Indeed the factors at $x-t_j$ cancel within each residue class.
The class of $b_i$ has just two shifts with opposite signs, and
their difference has valuation exactly one. Thus the phase has
a simple pole, precluding Artin–Schreier form. Its degree is bounded
absolutely. The [additive Weil bound, Mérai–Shparlinski–Winterhof,
Lemma 3.1](https://www.ricam.oeaw.ac.at/files/reports/22/rep22-33.pdf#page=9)
gives $O(\sqrt p)$ over $x$, also after excluding the boundedly
many forbidden residues. With $y$ included this is $O(p^{3/2})$.
These bounds multiply by CRT to give the stated square-root gcd loss.

Write $a_j=(g,|b_j-b_i|)$ for $j\ne i$. Choose $j_0$ with the
smallest $a_j$. Then
$$
 \sqrt{(g,D_i)}\le\left(\prod_{j\ne i}a_j\right)^{1/2}
               \le \prod_{j\ne i,j_0}a_j .
$$
For fixed $i,j_0,b_i$, the linear condition determines $b_{j_0}$
uniquely once the other six shifts are chosen. Each free shift
costs at most $2\sum_{1\le d<B}(g,d)\le 2B\tau(g)$.
Including $B$ choices for $b_i$ and the frequency factor $B$
proves the moment claim.

The number $m_z$ of pairs
$(n,a)$ giving $z$ satisfies $\sum_z m_z\ll HA$ and
$\sum_z m_z^2\ll P^{o(1)}HA(1+HA/g)$, by counting the positive
products $na'\equiv n'a\bmod g$. There are $A P^{o(1)}$ available
$a$ by inclusion-exclusion. Applying Hölder to $\sum m_z S(z)$
as in the linked proof, the eighth power relative to $H^8$ is
$$
 \ll P^{o(1)} \left(\frac1{HA}+\frac1g\right)
                    \left(\frac g{B^3}+\sqrt g\right)
 \ll P^{-0.1664+o(1)} .
$$
Indeed $HA\asymp P^{0.49975-1/12}$, $P^{0.3745}<g\ll P^{0.5}$.
This proves (2).

## 2. An average over all starting points

Let $\psi$ be any nonprincipal character modulo the odd cubefree
$q\asymp P^{1/2}$. Put $D\in\{U,V\}$, $L=\lfloor D/T\rfloor$.
We claim
$$
 \sum_{n\in[D/8,5D]}\left|\sum_{n<w\le n+L}\psi(w)\right|^2
       \ll P^{o(1)}DL.                                         \tag{3}
$$
Write $M$ for the conductor and $\psi_*$ for the primitive inducer.
When $M\le D$, insert the extra unit conditions by
inclusion-exclusion, then use Cauchy over the $P^{o(1)}$ divisors
$d$ of the product of primes of $q$ outside $M$. On writing $w=dm$,
the inner sum for fixed $d$ becomes, up to a unit factor, a sum of
$\psi_*(m)$ on a consecutive interval. For $n=dh+s$,
$0\le s<d$, this interval starts at $h+1$ and has length
$L_s=\lfloor(s+L)/d\rfloor$. The sum of $L_s$ over $s$ equals $L$.
For fixed $s$, cover the possible starting points by
$O(1+D/(dM))$ complete periods. Each period costs $O(M L_s)$ by
Parseval and the primitive Gauss sum, first discarding any full
character periods inside the short sum. Summation in $s$ gives
$O((M+D/d)L)$, as required.

When $M>D$ expand the square. The diagonal costs $O(DL)$.
For each pair of shifts with difference $0<h<L$ we need an
interval sum of
$\psi_*(w+h)\overline{\psi_*(w)}$, with extra coprimality conditions
at primes outside $M$. These impose $P^{o(1)}$ progressions of
step coprime to $M$ by inclusion-exclusion. The complete Fourier
coefficients before normalization are
$$
 \ll P^{o(1)}\sqrt{M(M,h)} .
$$
Indeed at $p^a\parallel M$ with $d=\min(a,v_p(h))<a$ the ratio
has period $p^{a-d}$. The complete bound over this period is
$O(p^{(a-d)/2})$ by
[the local correlation estimate (4)](strip-character-order.md#large-cubefull-part).
Its proof applies for $a\le2$ at every shift, since for $d=0$
the case $a\ge3$ never occurs. Lifting to $p^a$ costs at most $p^d$.
For $d=a$ use the trivial bound. Multiply by CRT, noting that the
progressions above just permute complete frequencies up to phases.
The intervals have length $O(D)=O(M)$, so completion costs at most
a logarithm. Since $\sum_{1\le h<L}\sqrt{(M,h)}\ll L\tau(M)$,
the off-diagonal is $O(P^{o(1)}L^2\sqrt M)$. This gives (3) as
$L\sqrt M\ll D$.

## 3. Common grids and the two coefficient sequences

Fix one row. Partition the integers into consecutive intervals $I$
of length $L$, allowing any of the $L$ translations of this grid.
Use the intervals meeting $[D/2,2D]$, with zero padding of the actual
coefficients. For the $S$ selected characters (or fewer), write
$G_I$ for the Gram matrix of $(\chi(w))_{w\in I}$ and $G_I^\circ$
for its off-diagonal part. A translation can be chosen so that
$$
 \sum_I\|G_I^\circ\|_{\rm Frob}^2\ll P^{o(1)} S^2 D .
$$
Indeed the average over translations is bounded by (3) divided by
$L$ for each distinct pair of characters. The diagonal operator
norm is at most $L$. Consequently, for $|\lambda_w|\le P^{o(1)}$,
$$
 \sum_{I,\chi}\left|\sum_{w\in I}\lambda_w\chi(w)\right|^2
       \ll P^{o(1)}DL(1+S/\sqrt L).                            \tag{4}
$$
To see this, bound each square sum over $\chi$ by
$P^{o(1)}L(L+\|G_I^\circ\|_{\rm Frob})$ and use Cauchy over
$O(D/L)$ intervals. The chosen grid works for all the coefficients,
which may also depend on the interval.

Choose the grids independently for $D=U,V$. As in the
[short-box estimate](strip-character-shift.md#2-completing-the-input-at-its-true-conductor),
each $u$ interval meets $O(1)$ partner $v$ intervals and conversely,
since $Y_r\asymp P/T$. The class $uv\equiv3\bmod4$ separates
into two pairs of residue restrictions. On each box expand
$D_\chi((uv-Z_r)/Y_r)$ in a separated Fourier series at scales
$X,Y$, using a fixed smooth cutoff on the doubled box. By (2)
the coefficients at $(i,j)\in\mathbb Z^2$ are bounded by
$$
 H P^{-0.0208+o(1)}(1+|i|+|j|)^{-4}.
$$
For fixed frequency the exponential factors on the two sides
are independent of $\chi$ and can be included in the coefficients
in (4). Cauchy over boxes and selected characters, then (4) on
each factor, gives a total per row, before global normalization, of
$$
 \ll P^{-0.0208+o(1)}\frac{H\sqrt{U X V Y}}{\varphi(q)}
                  \sqrt{(1+S/\sqrt X)(1+S/\sqrt Y)}.
$$
Here $\sqrt{U X V Y}=P/T\asymp qH$, and the original row mass is
$M_r\asymp H^2P^{-0.000125}$. This proves (1).

For the uniform numerical claim use $X\ge P^{0.125275}$ and
$Y\gg P^{0.249875}$. With $S=P^{0.1039}$ the square root in (1)
costs at most $O(P^{0.02063125})$. For $U\ge P^{0.3759}$ and
$S=P^{0.104}$ the cost is $O(P^{0.02055625})$.
At $U\asymp\sqrt P$, both
lengths are of order $P^{0.249875}$ and the cost for
$S=P^{0.1455}$ is $O(P^{0.0205625})$.

## 4. Grouping by the size of the input sum

For each character modulo $q$ set
$$
 d_\chi=\frac1{c_rH}\max_{0\le k\le4}\sup_{s\in\mathbb R}
                     |D_\chi^{(k)}(s)|.
$$
The following estimate includes every character, even the principal one:
$$
                   \sum_{\chi\bmod q} d_\chi^4\ll P^{0.0005+o(1)}.    \tag{5}
$$
All the functions have support in a common bounded interval. By
integration of the next derivative and Hölder, it suffices to bound
the fourth moment at fixed $s$ for derivatives of orders one through
five. Orthogonality costs at most $q$ times the number of solutions
in units to
$$
            (j_1j_2)^2\equiv(j_3j_4)^2\bmod q
$$
with all $j_i$ in the rounded support. The fixed derivatives of
the other weights are bounded. There are $O((c_r H)^2)$ choices
for the first pair. Their product determines the second product
to within $2^{\omega(q)}$ residue classes, and $25H^2<q$ for large
$P$. The divisor bound gives at most $P^{o(1)}$ choices of the
second pair. Thus the normalized bound is
$q P^{o(1)}/(c_r H)^2=P^{0.0005+o(1)}$.

**Corollary.** Write $x_0=\log_P X$, $y_0=\log_P Y$ and let
$\epsilon>0$ be fixed. The left side of (1) is $O(P^{-\delta})$
for some $\delta>0$ whenever
$$
 S \le P^{\min(x_0-0.0005,\,y_0-0.0005,\,0.49925/3)-\epsilon}.       \tag{6}
$$
In particular take $S=P^{0.1247}$ throughout the balanced range,
$P^{0.1252}$ in $F_{\rm high}$, or $P^{0.1664}$ near equal factors.

Indeed discard $d_\chi<P^{-2}$ by absolute values and split the
rest into dyadic levels in each row. For a level of size $P^s$,
the supremum of $d_\chi$ there is at most
$$
              P^{o(1)}\min(P^{-0.020675},P^{(0.0005-s)/4})
$$
by (2) and (5). The proof of (1) works with this supremum replacing
the leading power in (1), since four derivatives suffice for the
summable Fourier bounds. If $s\le\min(x_0,y_0)/2$ use the first
bound. If only $s>x_0/2$ costs a positive power in (1), the
combined exponent from the second bound is
$(s-x_0+0.0005)/4$, and similarly with $y_0$. If both cost powers
the combined exponent is $(3s-x_0-y_0+0.0005)/4$.
All are negative with a fixed margin by (6), since $x_0+y_0=0.49975$.
