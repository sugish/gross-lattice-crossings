# Grouping characters in the prime count itself

Take the [supply of rows](strip-balanced-supply.md) with
$r\equiv1\bmod36$, so the [cubefree estimate](strip-cubefree.md) applies.
Use [the prime projection](high-lower-square.md) and set
$G=P^{0.3328}$. This time the coefficient on the integers is the
prime indicator. We state the result for the original multiplier one.
It is uniform with the same proof for arbitrary row multipliers
$\lambda_r$, with nonunits switching off the corresponding row.

**Proposition.** In the full count first discard rows whose modulus
has a prime cube factor. On each retained row take any subset
$\mathcal S_r$ of the characters with $g=\operatorname{cond}(\chi^2)>G$
covered by the following union.

* Up to $K$ translates of one set $E$ as in
  [the kernel construction](high-packets.md) with $f=|E|\le P^{0.0831}$,
  $|E^5/E^4|\le fP^{o(1)}$ and $K\sqrt f\le P^{0.08265}$.
* Up to $P^{0.0001}$ families, each consisting of a fixed twist
  times the characters induced from a divisor $f\mid q$ with
  $f\le H/\sqrt2$. The divisor and twist can vary between families.

For some fixed $\delta>0$ we have
$$
 \frac P{\mathcal M}\sum_{r\ {\rm retained}}
 \left|\sum_{\chi\in\mathcal S_r} z_{r,\chi}\mathcal P_r(\chi,\lambda_r)\right|
               \ll P^{1-\delta},\qquad |z_{r,\chi}|\le1 .            \tag{1}
$$
Thus for multiplier one, writing $\mathcal C_r$ for the characters
with $g>G$ **outside** the selection,
$$
 Q(1)=(1+o(1))B_P+
 \frac P{\mathcal M}\sum_{r\ {\rm retained}}\sum_{\chi\in\mathcal C_r}
                            \mathcal P_r(\chi,1).                    \tag{2}
$$
We have no lower bound of the required strength for the second term.
One can take real parts for any selection. A lower bound for this second term with a
fixed margin above $-B_P$ would give a positive proportion of prime
weight directly. This is a separate sufficient route from
[the signed box test](high-conductors.md).

For instance, in the first line one can use intervals of consecutive
powers of a character. Taking $f\asymp P^{0.0831}$ and
$K\asymp P^{0.0411}$, with constants chosen to respect the cutoffs,
permits $P^{0.1242+o(1)}$ characters before restricting $g$. Such sets
can be built in any character group here by
[the subgroup-chain construction](high-packets.md#4-sets-available-at-every-modulus).
In fact a common translate can put **every** character in that
example above $G$. At most $P^{0.3328+o(1)}$ characters have
$g\le G$, by the [local decomposition](strip-balanced-characters.md#4-the-conductor-of-the-square).
Under a uniform common translate, each character is uniform among
the $\varphi(q)=P^{0.5+o(1)}$ possibilities. The expected number
below or at the cutoff is at most
$P^{0.1242+0.3328-0.5+o(1)}=P^{-0.043+o(1)}<1$.
Thus some translate has none.

The second line requires suitable divisors but can accommodate many
more characters. Neither line covers all large conductors.

## 1. The long variable

Assign a character in the union to just one covering part.
Apply [the convolution identity and the split at $P^{1/3}$](high-lower-square.md#3-from-the-two-estimates-to-primes).
For a product $n=mv$ with $m\le P^{1/3}$, the sum in $v$ on an
interval with $mv\equiv3\bmod4$ costs $O(P^{o(1)}\sqrt q)$
per nonprincipal character. Indeed, for an odd unit $m$ complete
the primitive character on the progression after inclusion-exclusion
of the extra unit conditions. All steps are coprime to its conductor.
Other $m$ contribute zero.

For the first line, the count of characters is at most
$Kf\le P^{0.1242}$. Use this bound and
$J=P^{0.24975}$ as an upper bound up to a constant for the number
of inputs $j$. Partial summation costs at most logarithmic factors
for the smooth weight and the extra factors in the convolution.
The exponent relative to $M_r\asymp JH$ is at most
$$
             1/3+1/4-0.749875+0.1242<0 .                            \tag{3}
$$

For the second line let $\chi=\chi_*\rho$, with $\rho\bmod f$,
and keep the terms in $j$ together in $D_\chi(s)$ of the
[short-box estimate](high-right-gram.md#1-a-smooth-burgess-shift).
For $k=0,1$, uniformly in $s$,
$$
       \sum_{\rho\bmod f}|D_{\chi_*\rho}^{(k)}(s)|^2
                   \ll P^{o(1)} H(H+f).
$$
Indeed orthogonality requires $j^2\equiv(j')^2\bmod f$ on units.
For each $j$ this allows at most $2^{\omega(f)}$ classes for $j'$.
All derivatives displayed here are uniformly bounded on the input
weights, and the rounding indicator is independent of $s$.
As the support in $s$ is fixed, integration and Cauchy bound the
sum of total variations and suprema by $P^{o(1)}\sqrt f H$.
Partial summation in $v$ is therefore valid at total relative cost
with exponent at most
$$
       1/3+1/4-0.749875+0.249875/2+0.000125<-0.0414 .
$$
The additional $0.000125$ accounts for $H/J$.

## 2. Bilinear blocks

Here $P^{1/3}/2\le U\le\sqrt{2P}$, $V=P/U$, $T=P^{0.250125}$,
$X=U/T$, $Y=V/T$. We have $X\ge P^{1/3-0.250125-o(1)}$ and
$Y\ge H/\sqrt2$. We detail the changes required by these smaller $U$.

For the first line use [the smooth shift](high-right-gram.md#1-a-smooth-burgess-shift).
Its final eighth power still satisfies
$$
       (1/(HA)+1/g)(g/B^3+\sqrt g)\ll P^{-0.1664}
$$
with $B\asymp P^{1/12}$ and $A\asymp H/B$.
Indeed $P^{0.3328}<g\ll P^{1/2}$, so even $1/\sqrt g$ suffices.
The [mean square over grid translations](high-right-gram.md#2-an-average-over-all-starting-points)
uses $L\sqrt M\ll D$ for $D=U,V$, $L=\lfloor D/T\rfloor$,
$M\le q$, which still holds. Thus (4) of
[the translated-set estimate](high-packets.md#2-averaging-a-weighted-gram-matrix)
applies, since $f\le\min(X,Y)$. Use the individual input bound
instead of splitting into levels. The resulting relative exponent is
at most
$$
 -0.020675+\tfrac12\max(0,0.08265-(1/3-0.250125)/2)
           <-0.00015
$$
before subpower losses, since the $Y$ factor costs no power.

For the second line apply [the plane-sum proof](high-upper-crt.md).
In its notation $f<U$, $f\le Y$ and $f/(HX)\ll P^{0.250125-1/3}$.
On the side $fm\le P^{0.499}$ we have $g/H^2\le P^{-0.00075}$.
The completion has $dg/H>1$ and $H/d\ge Hg/q\gg P^{0.082675}$.
These are the only new constraints in its first section. On the
other side $m\gg P^{0.249125}$, so the plane-sum estimate (4)
there is unchanged. Its extra term $(1+f/H)/X$ saves more than
$P^{-0.001}$. In particular each family still saves at least
$P^{-0.0002+o(1)}$, enough for their stated number.

## 3. Returning to primes

All estimates allow the separate interval restrictions, the
subpower coefficient bounds and the integral for $1/\log n$ in
[the prime projection](high-lower-square.md#3-from-the-two-estimates-to-primes).
For prime powers of exponent at least two, use that the windows
are disjoint. Even the crude count $P^{0.249975+o(1)}$ for the whole
selection gives a total normalized cost of at most
$$
 P^{0.375375+0.24975+0.249975+o(1)}=o(P)
$$
by summing over at most $O(\sqrt P\log P)$ powers and retaining
$1/\varphi(q)$. This proves (1).

For (2) the full positive count in any row is $O(JH)$, by counting
the integers in the progression for each $j$. Thus [discarding rows](strip-cubefree.md)
costs a power before character expansion. Apply the nonprincipal
low-conductor estimate with zero multipliers on those discarded
rows, and restore the principal component on the retained rows
using [the prime number theorem in the windows](high-limit-rotation.md).
This proves (2).
