# A complementary Gauss estimate for unequal factor lengths

Use the [sparse-frequency proposition](high-bdh-energy.md) with its
notation and hypotheses. The common selection can be enlarged to
$P^{0.049}$ frequencies, or to $P^{0.041}$ frequencies for a separate
selection on each box. Both contributions are
$O(P^{1-0.0005+o(1)})$. This argument still uses all the characters
at the specified conductor and fixed outer twist.

Keep the CRT expansion (5) there, with $m=g/D$. The trivial bound
for $D>P^{0.05}$ and the Fourier bound for
$P^{0.1}\le m\le2\max(X,Y)$ still save at least $P^{-0.001+o(1)}$
before accounting for the density $c_r$. In the latter estimate
replace the number of frequencies by $P^{0.049}$.
Now assume $D\le P^{0.05}$ and $m>2\max(X,Y)$.

## 1. One frequency on one box

For the bilinear root sum $S_{I,J}$ of [Section 2](high-bdh-energy.md#2-a-bilinear-root-sum-with-several-frequencies)
at a single unit frequency $t$ we have
$$
 \frac{|S_{I,J}|^2}{X^2Y^2}\ll P^{o(1)}
        \left(\frac{\sqrt m}{Y}+\frac1X\right).                     \tag{1}
$$
To see this use the square classes on that page. For a single pair
with roots $a\in A_I$ and $b\in B_J$ the kernel is $e_m(twab)$,
with $w$ a unit. In the range $Y\ge\sqrt m$ of interest, apply
Cauchy in $b$, then extend the sum of squares to
$$
 B^+=\{b\bmod m:\ \mu b^2\in J\bmod m\},
$$
including **all** nonunits. This makes the mean term exactly
diagonal. The result for this pair, squared, is at most
$$
 P^{o(1)}Y\sum_{a,a'\in A_I}
 \left|\sum_{b\in B^+}e_m(tw(a-a')b)\right|.
$$

For arbitrary $k$ the inner Fourier transform satisfies
$$
 \sum_{b\in B^+}e_m(kb)
   =|J\cap\mathbb Z|\,\mathbf1_{m\mid k}+O(P^{o(1)}\sqrt m).
$$
Indeed expand the indicator of $J$ on $\mathbb Z/m\mathbb Z$.
The zero frequency gives the displayed main term. Other frequencies
$0<|j|\le m/2$ have coefficients $O(1/|j|)$, and the complete sums
of $e_m(j\mu b^2+kb)$ have modulus at most $\sqrt{m(m,j)}$ by one
differencing and orthogonality, since $m$ is odd. It remains to use
$\sum_{1\le j\le m}(m,j)^{1/2}/j\ll P^{o(1)}$ by divisor summation.
Because $tw$ is a unit, only $a=a'$ gives a main term. This proves
(1) after summing over the $P^{o(1)}$ pairs of square classes.
For $Y<\sqrt m$, (1) holds trivially.

## 2. Combining the exponents

Write $X=P^x$, $Y=P^{0.49975-x}$. Before the factor $c_r^{-1}$ it
suffices to save $P^{-0.000625+o(1)}$ relative to $TXY$ on the sum
over boxes. In both cases below $m\ll P^{0.5}$ and $x\ge0.125275$.

* For a common selection $L=P^{0.049}$, use (1) if $x\le0.14985$.
  Then $Y\ge P^{0.3499}$, giving a saving of $P^{-0.04995+o(1)}$
  per frequency. For $x\ge0.14985$ apply (3) of the linked estimate.
  Its right side, up to $P^{o(1)}$, is bounded by a constant times
  $L^3(P^{-0.14985}+P^{-0.249625})+L^4(P^{-0.3245}+P^{-0.49975})$,
  so its fourth root saves $P^{-0.0007125}$.
* For separate selections $L=P^{0.041}$, use (1) if $x\le0.1665$.
  Now $Y\ge P^{0.33325}$, saving $P^{-0.041625+o(1)}$ per frequency.
  If $x\ge0.1665$, the single-frequency estimate from (3) of the
  linked note gives the same saving on average over boxes, since
  $1/X+m/(H^2Y)\ll P^{-0.1665}$. The triangle inequality applies
  even when the chosen unit at each position on the list depends
  on the box.

Restore $c_r^{-1}\ll P^{0.000125}$ as in
[the normalization](high-bdh-energy.md#3-retaining-the-gauss-phase)
to obtain the assertions.

## 3. Overlap with the sparse character estimate

At a selected frequency in each box also select at most $S=P^{0.21}$
characters at fixed row, conductor, twist and inclusion-exclusion
divisor. The selection may depend on the frequency and box.
The contribution at the intersection of the two selections is
$O(P^{1-0.00213+o(1)})$, even with additional scalars of modulus at
most one on these characters. This bound on an intersection does
not give an unrestricted removal of $P^{0.21}$ characters.

For an interval $J$ of length $Z\ge1$ at any position and
coefficients bounded by one, the fourth moment satisfies
$$
 \sum_{\rho\bmod g}\left|\sum_{n\in J}b_n\rho(n)\right|^4
 \ll P^{o(1)}(g Z^2+Z^4).
$$
By orthogonality this costs at most $g\sum_\lambda m_\lambda^2$,
where $m_\lambda$ counts pairs of units in $J$ in ratio $\lambda$
modulo $g$. Terms with $m_\lambda\le1$ cost $O(gZ^2)$. Otherwise
the shortest nonzero vector in the lattice $u=\lambda v\bmod g$
has sup norm $D_\lambda\le Z$ by subtraction. Its determinant
with all solutions in $J^2$ runs through multiples of $g$ in an
interval of length $O(Z D_\lambda)$. At each value all solutions
lie on a line with spacing at least $D_\lambda$. Consequently
$m_\lambda\ll Z/D_\lambda+Z^2/g$. For $1\le D<g$ the number of
$\lambda$ with $D_\lambda\le D$ is at most
$O(D\sum_{1\le v\le D}(v,g))\ll D^2P^{o(1)}$, since a nonzero
short vector then has $v\ne0$. This count is trivial for $D\ge g$.
Sum by dyadic lengths to obtain the fourth moment.

At a fixed smooth box frequency in the [completion](high-bdh-energy.md#3-retaining-the-gauss-phase)
the factor sums $A_\rho,B_\rho$ on intervals of lengths $X,Y$
have coefficients independent of $\rho$. For the selected characters
$\mathcal E$, Hölder and the fourth moments give
$$
 \sum_{\rho\in\mathcal E}\frac{|A_\rho B_\rho|}{XY}
 \ll P^{o(1)}\sqrt S\,(1+g/X^2)^{1/4}(1+g/Y^2)^{1/4}.
$$
The Gauss factor in (4) of the linked note has modulus $1/\sqrt g$
for each character with primitive square. The same normalization
as there, including $N\le H$, the summable smooth Fourier bounds
and at most $L=P^{0.049}$ selected frequencies, gives relative cost
$$
 \ll P^{o(1)}\frac{L\sqrt S}{c_r}
              (1/g+1/X^2)^{1/4}(1/g+1/Y^2)^{1/4}.
$$
Its exponent is at most
$0.049+0.105+0.000125-(0.25055+0.3745)/4=-0.0021375$.

In particular, after discarding the noncubefree rows as in
[the sparse character estimate](high-right-gram.md#4-grouping-by-the-size-of-the-input-sum),
one may remove its row-wise sets of characters **and** the frequencies
of the present note. Subtract the two contributions and add back the
intersection just bounded. The full character removal still uses the
cardinality conditions of the linked corollary, including $P^{0.1252}$
for the signed test and $P^{0.1664}$ near equal factors.
