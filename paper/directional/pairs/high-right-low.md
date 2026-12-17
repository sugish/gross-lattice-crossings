# A short Mellin band with all large conductors present

The [Mellin formulation](high-right-mellin.md#1-why-these-frequencies-occur)
allows a second reduction, independent of excising characters with
large values. In any one short interval of heights we can bound the
sum of absolute values over **all** the high characters. The key
estimate uses the eighth moment of a completed smooth sum of length
at most $q/U$ up to subpower factors. Its fourth power still has
length at most $q$ up to a constant.

Use the [quadratic rows](strip-balanced-model.md#1-rows-and-weights)
after [removing rows with a prime cube in the modulus](strip-cubefree.md).
In each row let $\mathcal H_r$ consist of the characters modulo
$q=q(r)$ with $\operatorname{cond}(\chi^2)>P^{0.3745}$.
Use $H=P^{0.249875}$, $T=P^{0.250125}$, $c_r\asymp P^{-0.000125}$,
$V=P/U$ and $P^{0.3754}\le U\le\sqrt{2P}$. For arbitrary coefficients
bounded by $P^{o(1)}$, including any restrictions on the two residue
classes modulo four, put
$$
 A_\chi(t)=\frac1U\sum_{U\le u<2U}\alpha_u\chi(u)(u/U)^{it},
 \qquad
 B_\chi(t)=\frac1V\sum_{V/2\le v\le2V}\beta_v\chi(v)(v/V)^{it}.
$$
Write $D_\chi(s)=\sum_j V_{r,j}(s)\overline{\chi(-4j^2)}$ with the
[original rounding condition](strip-balanced-characters.md#1-a-projection-identity),
$G_\chi(y)=D_\chi((Pe^y-Z_r)/Y_r)$ and
$\widehat G_\chi(t)=\int G_\chi(y)e^{-ity}\,dy$.

**Proposition.** For each row take any interval $I_r$ of length
$O(P^\tau)$, with no restriction on its centre. One has
$$
 \frac P{2\pi\mathcal M}\sum_r\frac1{\varphi(q)}
 \sum_{\chi\in\mathcal H_r}\int_{I_r}
    |\widehat G_\chi(t)A_\chi(t)B_\chi(t)|\,dt
 \ll P^{-0.000125+o(1)}                                          \tag{1}
$$
in both of the following ranges:

* $\tau=0.0175$ throughout the indicated balanced range.
* $\tau=0.018$ for $U\ge P^{0.3759}$, as in the
  [one-sided test](strip-balanced-characters.md#5-a-test-using-only-congruences).

The normalization is that of the bilinear test divided by $P$.
In particular deleting these bands changes the one-sided sum
by $o(B_P)$, also after summing its fixed rectangles and dyadic
blocks. One may take intervals symmetric about zero to preserve
reality. The proof allows arbitrary subcollections of characters
and arbitrary measurable subsets of the specified interval for
each character. The bound does not cover the full range of heights
of order $T$.

## 1. The off-diagonal eighth moment

Let $W$ be a fixed real smooth compactly supported function on
$(0,\infty)$, equal to one on $[1,2]$. Define
$$
 K(\psi)=\frac1U\sum_n W(n/U)^2\psi(n).
$$
We claim
$$
                \sum_{\substack{\psi\bmod q\\\psi\ne\chi_0}}
                     |K(\psi)|^8\ll P^{o(1)}q/U^4 .               \tag{2}
$$
Fix a conductor $f\mid q$, $f>1$. Remove the extra coprimality
conditions of $\psi$ by inclusion-exclusion over squarefree $d$
supported on primes of $q$ outside $f$, so $df\mid q$. For each
term the primitive inducer $\psi_*$ has a vanishing zero frequency.
Poisson summation and its primitive Gauss sum give, up to a scalar
of modulus one,
$$
     \frac1{d\sqrt f}\sum_{h\ne0}\overline{\psi_*(h)}
                      \widehat{W^2}\left(\frac{hU}{df}\right),
$$
where this Fourier transform uses $e^{-2\pi i xy}$. Truncate to
$|h|\le N=P^\epsilon df/U$ with negligible error for any fixed
$\epsilon>0$, and skip the term if $N<1$. The transform weights
are independent of the primitive character and uniformly bounded.

Separate signs and raise the positive-index polynomial to the fourth
power. Its coefficients are $P^{o(1)}$ by the divisor bound and its
length is at most $N^4$. Enlarging the sum of squares from primitive
to all characters modulo $f$ and using orthogonality gives for this
$d,f$ an eighth moment at most
$$
  P^{o(1)}\frac{(f+N^4)N^4}{d^8 f^4}
  \ll P^{8\epsilon+o(1)}\,\frac{q}{U^4}.
$$
Indeed $(df/U)^4\le(q/U)^4\ll q$ by $U\ge P^{0.3754}$.
Summing the subpower number of terms by Hölder and letting
$\epsilon$ be arbitrarily small proves (2).

Put $\delta=\max(0,\log_P(\sqrt P/U))$, so
$U\asymp P^{1/2-\delta}$, $V\asymp P^{1/2+\delta}$.
For each real $t$ and each set $\mathcal E$ of $S$ characters,
$$
 \sum_{\chi\in\mathcal E}|A_\chi(t)|^2
 \ll P^{o(1)}
   \min\{P^\delta,\ 1+S^{7/8} P^{-3/16+\delta/2}\}.               \tag{3}
$$
The first bound follows from orthogonality over all characters.
For the other bound use the vectors
$U^{-1/2}W(n/U)\chi(n)(n/U)^{it}$ paired with the coefficient vector
of norm at most $P^{o(1)}$. The common twist cancels in the Gram
matrix, whose diagonal is $O(1)$. In each row the off-diagonal
arguments $\chi\overline{\chi'}$ are distinct and nonprincipal.
By Hölder and (2) the absolute off-diagonal row sum is at most
$P^{o(1)} S^{7/8}q^{1/8}/\sqrt U$. The maximum row sum bounds
the operator norm and proves (3).

## 2. The weighted smaller factor

Set $d_\chi=\sup_s|D_\chi(s)|/(c_r H)$. The
[smooth Burgess estimate](high-right-gram.md#1-a-smooth-burgess-shift)
and the [input fourth moment](high-right-gram.md#4-grouping-by-the-size-of-the-input-sum)
give
$$
 \max_{\chi\in\mathcal H_r}d_\chi\ll P^{-0.020675+o(1)},\qquad
 \sum_{\chi\bmod q}d_\chi^4\ll P^{0.0005+o(1)}.
$$
Consequently for every $t$,
$$
 \left(\sum_{\chi\in\mathcal H_r}d_\chi^2|A_\chi(t)|^2\right)^{1/2}
 \ll P^{o(1)}
   \left(P^{-0.020675}+P^{0.000125+5\delta/14-3/56}\right).       \tag{4}
$$
To see this, discard $d_\chi<P^{-2}$ trivially and take a dyadic
level with $S=P^s$ characters. The constant term in the second
bound of (3) uses the displayed maximum. For the remaining part,
the fourth moment gives a level maximum $P^{0.000125-s/4+o(1)}$,
so the exponent after taking square roots is at most
$$
 0.000125-\frac s4+
       \min\left\{\frac{\delta}2,\frac{7s}{16}-\frac3{32}
                                      +\frac{\delta}4\right\}.
$$
The two alternatives cross at $s=(1.5+4\delta)/7$. The expression
increases up to this point and decreases thereafter, proving (4).

## 3. Integrating the larger factor

Uniformly for any interval $I$ of length $O(P^\tau)$,
$$
 \sum_{\chi\bmod q}\int_I |B_\chi(t)|^2\,dt
 \ll P^{o(1)}(1+qP^\tau/V)
 \ll P^{o(1)}(1+P^{\tau-\delta}).
$$
Indeed absorb its centre into the coefficients and majorize the
interval by a smooth nonnegative weight at scale $P^\tau$.
Orthogonality imposes $v'\equiv v\bmod q$ and the integral costs
$O(P^\tau(1+P^\tau|v-v'|/V)^{-2})$.

Since $G_\chi$ has support of length $O(1/T)$,
$|\widehat G_\chi(t)|\ll c_r H d_\chi/T$.
In a single row normalized with $M_r$ in place of $\mathcal M$,
the prefactor satisfies $P c_rH/(\varphi(q)M_r T)\ll1$.
Apply Cauchy over the characters and the height together, using
(4) pointwise and the last integrated estimate. The row bound is
$$
 P^{o(1)}\left(P^{-0.020675}+P^{0.000125+5\delta/14-3/56}\right)
                   P^{\tau/2+\max(0,\tau-\delta)/2}.
$$
The first term has exponent at most $-0.020675+\tau$.
When $\delta\le\tau$, the second exponent is at most
$0.000125-3/56+\tau$. For $\delta\ge\tau$ it is largest at
$\delta=0.1246$ or $0.1241$, respectively. Substitution gives
at most $-0.0001964$ in the first range and $-0.000125$ in the
second. Averaging with weights $M_r/\mathcal M$ proves (1).
