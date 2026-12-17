# Sieve the row polynomial in dimension one

**Proposition.** In the [prime row construction](strip-balanced-supply.md)
one may fix **any** $0<\kappa<1/4$. There are
$\gg_\kappa R/(\log R)^2$ primes $r\equiv1\bmod36$ with
$1.2P\le3q(r)^2\le1.8P$ and $P^-(q(r))>R^\kappa$.
Consequently, in the [squared sum with the shorter factor shared](cross-upper.md#2-direct-removal-in-the-squared-sums),
for $U\le P^a$ and fixed $a<0.3746875+\kappa/8$, one may omit
all same-row terms and **every** pair with $(q(r),q(s))>1$ at a
power saving. In particular any fixed $a<0.4059375$ is available
by choosing $\kappa$ first, sufficiently close to $1/4$.
The remaining off-diagonal pairs still have two different moduli.

## The polynomial

Write $G(x)=13x^4+2x^2-3$, $q(x)=G(x)/12$ and
$F(y)=(y^2+13)^2-6760$. Then $F(13x)=13^3G(x)$.
There is no integral root of $F$ because $82^2<6760<83^2$.
A monic quadratic factorization over the integers would have the form
$(y^2+by+c)(y^2-by+d)$. We have $cd=-6591$ and $b(d-c)=0$,
so $b=0$ and $c+d=26$. But then $(c-13)^2=6760$.
Gauss's lemma proves irreducibility over the rationals, also for $G$
by rescaling. [Lean](../../../lean/GrossCrossings/Directional/CrossQuartic.lean)
checks the rescaling identity, irreducibility of $F$ over the integers
and the final exponent inequalities. The sieve is a paper argument.

## Distribution of the roots and sieving

For primes $\ell\ge5$ use the number $\rho(\ell)$ of unit roots of
$G$ and $g(\ell)=\rho(\ell)/(\ell-1)$ as in the row construction.
By [Irving, Lemma 2.1, (3)](https://arxiv.org/pdf/1410.3333#page=3),
$$
 \sum_{5\le\ell\le z}g(\ell)\log\ell=\log z+O(1).
$$
To avoid any fixed-prime obstruction in invoking that lemma, apply it
to $q(36x+1)\in\mathbb Z[x]$, irreducible with positive leading
coefficient and constant term 1. It is 1 modulo 2 and 3, has no roots
modulo 5 (a root would give $(36x+1)^2=3\bmod5$), and has at most
four roots at every larger prime. At $\ell\ge5$ its unit roots count
exactly the required roots, since $G(0)=-3$ and $G(1)=12$.
In particular $g(\ell)<1$. Partial summation and
$g(\ell)\ll 1/\ell$ give the dimension-one condition
$$
 \prod_{w\le\ell< z}(1-g(\ell))^{-1}
 =\frac{\log z}{\log w}\left(1+O(1/\log w)\right)
 \qquad(5\le w\le z)
$$
and $V(z)\asymp1/\log z$ for the product of $1-g(\ell)$ below $z$
over primes at least 5.

Fix $2\kappa<\theta<1/2$. Use the same positive von Mangoldt
weights and fixed interval $(AR,BR]$ as in the row construction,
with sieve level $D=R^\theta$ and $z=2R^\kappa$. The factor 2
takes care of the strict cutoff. The proof there of
$\sum_{d\le D}|E_d|\ll R/(\log R)^{14}$ works unchanged:
$36D\le\sqrt y/(\log y)^{50}$ for both endpoints eventually, as
required by [Bombieri–Vinogradov in Aivazidis–Sofos, Theorem 3.1](https://arxiv.org/pdf/1308.5701#page=6).
Use the lower linear sieve as in
[Irving, §4, first display](https://arxiv.org/pdf/1410.3333#page=7)
with the distribution and dimension just verified. Its factor
$f_1(\log D/\log z)$ tends to $f_1(\theta/\kappa)>0$.
Thus the weighted count is $\gg R/\log R$. Removing proper prime
powers and dividing by $\log R$ gives the stated supply.
Any subsequent deletion of a power-saving number of rows preserves it.

## Cost in the unshifted square

For each $r$, there are $O_\kappa(1)$ primes dividing $q(r)$,
all above $R^\kappa$. Each has at most four residue classes for $s$,
hence $O_\kappa(R^{1-\kappa})$ possible partners in total, including
the row itself. The maximum absolute sum over the long factor in one
row is $\ll P^{0.1249375+o(1)}$ by
[the individual estimate](high-delay-rectangles.md#4-offsets-and-choice-of-orientation).
Sum the other factor over all entries, of total mass at most
$\mathcal M P^{o(1)}$. After multiplication by $U/\mathcal M^2$
the cost is
$$
 \ll P^{a+0.1249375-0.499625-\kappa/8+o(1)} .
$$
For $\kappa=0.24$ and $a=0.404$ the exponent is $-0.0006875$
before the $o(1)$. This bound is absolute and does not use an
average over translates.
