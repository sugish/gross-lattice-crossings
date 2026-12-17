# What can be removed from the high-conductor sum?

Start with [the one-sided question](strip-balanced.md#the-remaining-one-sided-question).
The target is $F_{\rm high}\ge-0.925 B_P$ along an unbounded sequence,
where $B_P\sim2P/\log P$. **This remains open.** The results below
do not use Hypothesis H.

* [The signed comparison](high-lower.md), [prime bands](high-upper-credit.md)
  and [the extra Type I level](cross-right.md) give
  $F_{\rm high}\ge-12.8111 B_P$ for all sufficiently large $P$,
  with the fixed mesh chosen sufficiently fine. The last step
  improves the earlier $-12.817 B_P$. The stronger numerical bound
  [$-11.5641 B_P$](cross-right-ties.md) concerns a **different** sum.
  [A local redistribution](cross-right-switch.md) shows why the two
  tests cannot be identified just from the maximal Type I estimates.
* [A comparison with three positive masses](high-lower.md#4-returning-to-the-high-conductor-test)
  locates the difficulty more precisely. Let $A$ be the actual prime
  weight. Let $C$ be the combined cost of the three-prime region and
  the positive terms actually omitted on a near-tie face. Then
  $A-C\ge0.00074B_P$ suffices, and $A-C\ge0.00057B_P$ is necessary
  for the target at large $P$. Neither margin is known.
* The reduction below keeps the signs and removes several classes of
  terms with a power saving. In particular a concentration on a few
  translates of a structured set of characters cannot account for
  failure by a fixed positive fraction of $B_P$.

## A simultaneous reduction

Use the [fixed rectangles](strip-least-boxes.md) and
[the original projection](strip-balanced-characters.md#5-a-test-using-only-congruences).
Each block has a factor $U\le\sqrt{2P}$ with $U\ge P^{0.3759}$
and partner scale $V=P/U$. Write $T=P^{0.250125}$, $X=U/T$,
$Y=V/T$, $H=P^{0.249875}$ and $g=\operatorname{cond}(\chi^2)$.

**Proposition.** The following operations in order give a sum
$F_{\rm rem}$ satisfying $F_{\rm high}=F_{\rm rem}+O(P^{1-\delta})$
for some $\delta>0$ with the fixed parameters below. Use the real
part if the selections do not respect conjugation.

1. [Discard the rows with a prime cube dividing the modulus](strip-cubefree.md)
   in the original positive model, then project the retained rows.
2. If desired, in each retained row exclude from either factor all
   occurrences of any prescribed labels $\ge P^{0.3754}$, with
   average number of labels per row at most $P^{0.3746}$.
3. Remove the whole [additional conductor band](high-top-rounding.md)
   up to $P^{\min(0.37475,0.3746875+(0.5-\log_P U)/2)-\epsilon}$
   for fixed $\epsilon>0$, keeping the initial cutoff $P^{0.3745}$
   if larger.
4. In each remaining conductor and outer twist, after
   [Poisson completion](strip-character-shift.md#2-completing-the-input-at-its-true-conductor),
   remove any $P^{0.049}$ or fewer integer frequencies $t$ per divisor
   and rounding frequency, **common to all short boxes and characters**
   for those data.
5. At the remaining frequencies remove the union of the following
   character selections, fixed per row and dyadic block. Each line
   permits arbitrary subsets.
   * [Sparse sets](high-right-gram.md#4-grouping-by-the-size-of-the-input-sum)
     of size at most $P^{0.1252}$, or $P^{0.1664}$ for $U\asymp\sqrt P$.
     This includes [the exceptional Mellin values](high-right-mellin.md)
     with the coefficients in use.
   * [Translates](high-packets.md) of a set $E$ of size $f\le\min(X,Y)$
     with $|E^5/E^4|\le fP^{o(1)}$. Allow $K$ translates provided
     $K\sqrt f\le P^{0.1252}$, or $\le P^{0.1664}$ for $U\asymp\sqrt P$.
     Taking $E$ to be consecutive powers of a character is one example.
   * Up to $P^{0.0001}$ [families with fixed twist](high-upper-crt.md),
     each of the form $\lambda\rho$ with $\rho$ running over characters
     modulo a divisor $f\mid q$, $f\le Y$. The divisor and twist can
     differ between families.

6. In the Mellin representation of what is left, remove one
   [interval of heights](high-right-energy.md) of length $O(P^{0.023})$
   at any position per row and block. This step uses all remaining
   characters. The real height in this integral is distinct from the
   integer Poisson frequency $t$ in step 4.

The character operations leave the factor coefficients unchanged.
Zeroing labels in step 2 preserves their separated form. There is
no permission here to select different labels for different characters.

**Proof.** For step 1 compare the original and restricted positive
sums and apply the projection theorem to each. This avoids bounding
a partial character sum on the discarded rows. Step 2 uses the
[absolute bound after combining characters at each entry](high-count.md#3-deleting-factors-from-the-actual-large-conductor-sum).
The subsequent estimates hold row by row, so they apply to the
resulting indicator coefficients. In step 3 the conductor cutoff is
constant on each block. Thus step 4 still sees every character of
each remaining conductor and twist. Apply the
[energy estimate](high-bdh-energy.md) with the
[complementary Gauss bound](high-bdh-gauss.md).

Assign each character of step 5 to its first covering set. The
cited estimates control each selection summed over **all** frequencies.
It remains to bound its overlap with step 4. For each $t$ in the
overlap the Gauss multiplier has modulus $1/\sqrt g$ after division
by the conductor in [formula (4)](high-bdh-energy.md#3-retaining-the-gauss-phase).
The input length is at most $H$. All other character-dependent
scalars have modulus at most one. Since $t$ was common to the boxes,
we can choose the two grids anew. For each separated smooth Fourier
mode use Cauchy over characters and partner boxes exactly as in
[the two-factor argument](high-right-gram.md#3-common-grids-and-the-two-coefficient-sequences).
Writing $L_X,L_Y$ for the losses in the two **squared** estimates,
the relative cost after summing the selected frequencies is
$$
 \ll P^{0.049+0.000125+o(1)} g^{-1/2}\sqrt{L_X L_Y}.
$$
Here $TXY\asymp qH$, $M_r\asymp P^{-0.000125}H^2$ and the smooth
Fourier coefficients are summable uniformly in $t$. The conductor,
twist, divisor counts and the rounding Fourier norm cost $P^{o(1)}$.

For translates use $L_X=1+K\sqrt{f/X}$ and its $Y$ analogue by
[the weighted Gram bound (4)](high-packets.md#2-averaging-a-weighted-gram-matrix).
Sparse sets are the case $f=1$. For a fixed twist modulo a divisor
use orthogonality on each interval, so $L_X=1+f/X$, $L_Y=1+f/Y$.
Indeed each residue contains $O(1+X/f)$ terms on the first interval
and the character sum costs at most $f$ times the resulting square sum.
In the latter case summing over the families costs another $P^{0.0001}$.
Even with $X\ge P^{0.125275}$, $P^{0.249875}/\sqrt2\le Y\le P^{0.374475}$,
both costs are $O(P^{-0.013+o(1)})$ relative to the row mass.
For instance the latter exponent is at most
$0.049+0.000125+0.0001-0.3745/2+(0.374475-0.125275)/2=-0.013425$.
This bounds the intersection of steps 4 and 5.

For step 6 first apply [the short Mellin bound](high-right-low.md)
with its [multiplicative energy refinement](high-right-energy.md)
to the remaining characters with the entire Poisson expansion.
Subtract the contribution from the frequencies deleted in step 4.
Each such term of the completed input is supported on an interval
of length $O(1/T)$ in $\log(uv/P)$, since the smooth weights retain
their common support after transforming in the input variable.
Its supremum is $O(H/\sqrt g)$ up to the rounding Fourier coefficient,
so its Mellin transform is $O(H/(T\sqrt g))$ with the same convention.
This use of a single transform requires the choice in step 4 to
be independent of the box and the separated Fourier modes.
For each height the normalized factor polynomials there satisfy
$\sum_\chi|A_\chi|^2\ll P^{0.1246+o(1)}$ and
$\sum_\chi|B_\chi|^2\ll P^{o(1)}$ by orthogonality. Cauchy in the
characters and the length of the height interval now give relative
exponent at most
$$
 0.049+0.000125-0.3745/2+0.023+0.1246/2=-0.052825
$$
before subpower losses. The finitely many rectangles and logarithmic
number of dyadic blocks preserve a fixed saving. This completes the proof.

The available interval in step 6 is short compared with the natural
Mellin scale $P^{0.250125}$. Summing its bound over a cover of that
scale loses the saving.

## Where a sign is still needed

One can impose these deletions before trying to prove a bound with
a fixed margin, such as $\Re F_{\rm rem}\ge(-0.925+\eta)B_P$
for fixed $\eta>0$. At exactly the threshold one must retain the
error term. The estimates cannot be summed over a partition of all
characters without losing the saving. In fact
[an obstruction for general coefficients](high-right-packets.md)
persists when the entire Mellin integral is kept signed but absolute
values are taken between sufficiently small groups. Its coefficients
are chosen signs, so it does not resolve the signed prime test.

## Other ways to isolate the remaining problem

* **Count primes directly.** At multiplier one,
  [the prime projection](high-lower-square.md) handles all nonprincipal
  characters with $g\le P^{0.3328}$. The
  [prime count after grouping higher characters](high-prime-packets.md)
  has principal term $(1+o(1))B_P$. Bounding the rest from below with
  a fixed margin above $-B_P$ would suffice for primes. Its cutoff
  and its weights differ from those of $F_{\rm high}$.
* **Use additive characters.** First remove the zero mode and
  [whole small denominators](high-delay-additive.md#3-a-second-cutoff-by-reduced-denominator).
  On the remaining modes use the initial cutoff on that page,
  [the nonstationary extension](high-top-additive.md) and then
  [the estimate near rational points](high-top-major.md). This leaves
  $b\bmod q$ with $q/(b,q)>P^{0.3745}$ and
  $|kb-aq|>P^{0.250125}/200$ for all coprime $a,k$ with
  $1\le k\le P^{0.041}$. This alternative expansion estimates the
  same signed test. Its exclusions have not been combined with
  steps 3–6 above.
* **Keep the original rows in a second moment.**
  [Repeated neighbours](high-delay-rectangles.md) bound all the
  rectangles inside one row and give two choices for Cauchy.
  If $U\le P^{0.49965}$ the shorter-side version discards the entire
  same-row term. Correlations between distinct rows remain.
* **Test the signed factorization coefficient itself.**
  [The residue-moment criterion](high-limit-moment.md) would suffice
  with a square-root estimate at any fixed moment above $4004/1999$.
  This is an open sufficient condition. The sharpness examples there
  concern less structured coefficients.

[What changes when the congruence or the sequence varies](high-comparisons.md)
 · [Reproduction and Lean scope](CHECKS.md#large-conductors)
