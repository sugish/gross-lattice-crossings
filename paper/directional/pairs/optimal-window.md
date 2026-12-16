# The sharp threshold in the three-group comparison

For a fixed center moment of order $\nu\ge8$, the upper endpoint
for the height exponent in the comparison below is

$$
 \tau_0=\frac{13\nu-4}{30(\nu-1)}
       =\frac{13}{30}+\frac{3}{10(\nu-1)} .
$$

This sharpens the [interpolation argument](general-windows.md#9-interpolation-for-all-fixed-powers)
when $\nu>8$ and agrees with its $10/21$ when $\nu=8$.
Sharpness refers to a system of inequalities for limiting exponents.
Whether a different argument permits shorter prime intervals is open here.

## 1. Prime estimate and example

Keep the assumptions, notation and conclusion (2) of
[the short-interval theorem](general-windows.md#1-the-estimate-and-the-moment-condition).
In particular the modulus is $P^{a+o(1)}$ for arbitrary fixed
$a>0$, eight times an odd squarefree integer with largest prime
factor $O(\log P)$, and the quotient defining the coset has exponent
dividing two. The main term retains the possible exceptional real zero.
The center sum $M$ satisfies
$\int_{-P^\tau}^{P^\tau}|M(t)|^\nu dt\le K^\nu P^{\sigma+o(1)}$
uniformly over the coefficients in (1) there.

**Extension.** For fixed $\nu\ge8$, take
$0<u_-\le u_+<\tau$ and $13/30\le\tau<\tau_0$. Define

$$
 r=1/\nu,\qquad
 \Delta=\frac{13-4r}{30}-(1-r)\tau=(1-r)(\tau_0-\tau).
$$

The same conclusion holds for
$0\le\sigma<\min(\sigma_0,\nu\Delta/2)$, where $\sigma_0>0$
is the small-set and Type I allowance from
[Sections 3–5](general-windows.md#3-frequencies-of-small-measure)
at the chosen height.

For example, take any fixed $d,\lambda>0$ and centers $(n/\lambda)^d$
over $K$ distinct positive integers $n\asymp R=P^{1/d}$.
Choose an integer $k\ge4$ such that $k/d\ge(13k-2)/(15(2k-1))$.
Then [the product moment (3)](general-windows.md#2-which-powers-and-how-many-centers)
gives the estimate for $\nu=2k$, $\sigma=k\epsilon$ and
$K\ge R P^{-\epsilon}$, for sufficiently small fixed $\epsilon>0$
after fixing $\tau$. The available range is

$$
 0<u_-\le u_+<\frac{13k-2}{15(2k-1)}.
$$

Indeed choose $\tau$ strictly between $\max(u_+,13/30)$ and the
displayed upper endpoint. At $d=12$, $k=6$, this changes the
endpoint from $4/9$ to $76/165$.

## 2. Reduction to linear inequalities

Since $\tau<10/21$, the same frequency decomposition and grouping
as in [Section 7](general-windows.md#7-a-gain-from-an-eighth-moment)
apply. Only the comparison of the three group amplitudes changes.
On a common dyadic level set of measure $P^\beta$ the three
normalized polynomials of lengths $P^{\alpha_i}$ have sizes
$\asymp P^{-v_i}$. Work with limiting exponents as in
[the three-group argument](general-windows.md#6-three-groups-up-to-the-exponent-1330).
Thus $\sum_i\alpha_i=1$. For $\beta\le0$ use the small pointwise
bound $|M|\le KP^{-\kappa}$ on the complementary frequencies.
If $2v_i\ge\beta$, use that same bound with the second moment
of the other two polynomials multiplied together. Their product
has length $P^{1-\alpha_i+o(1)}$ with $1-\alpha_i\ge1-\tau>\tau$.
These cases save a fixed power as before.

Otherwise the mean square, classical large-value bound,
[Guth–Maynard, Theorem 1.1](https://arxiv.org/pdf/2405.20552#page=1)
and fourth moment give, respectively,

$$
 \begin{aligned}
  2v_i&\ge\beta+\alpha_i-\tau,\\
  6v_i&\ge\beta+2\alpha_i-\tau,\\
  4v_i&\ge\beta+\min(2\alpha_i/5,8\alpha_i/5-\tau),\\
  4v_i&\ge\beta-\max(0,\tau-2\alpha_i).
 \end{aligned}                                                     \tag{1}
$$

Put $S=\sum_i v_i$ and $G=4S-4(1-r)\beta$. We prove

$$
                      G\ge 2\Delta .                              \tag{2}
$$

Indeed this suffices since Hölder bounds the integral of $|M|$
on this set by $K P^{(1-r)\beta+r\sigma+o(1)}$.
The gap $\Delta/2-r\sigma>0$ gives a fixed power saving after
multiplication by $P^{-S}$, even after allowing for the
$P^{o(1)}$ factors. As before the argument with limiting exponents
is uniform by passing to a convergent subsequence of any putative
sequence of bad blocks and bins.

## 3. Proof of the comparison

Summing the first and second bounds of (1) separately gives

$$
 G\ge (2+4r)\beta+2-6\tau,\qquad
 G\ge 4/3-2\tau-(2-4r)\beta.                                    \tag{3}
$$

**A short group.** If some $\alpha_i<\tau/2$, use the fourth
moment there and twice the first inequality for each other index.
Then $G\ge(1+4r)\beta+2-5\tau$. Weight this by $2-4r$ and the
second bound of (3) by $1+4r$ to get

$$
 3G\ge 16/3-8r/3-12(1-r)\tau
      =12\Delta+(2-16r)/15\ge12\Delta .
$$

Henceforth $\alpha_i\ge\tau/2$ for all $i$, so $4v_i\ge\beta$.
Call an index large if $\alpha_i>5\tau/6$. There are at most two
because $\tau\ge13/30$.

**No large index, or $\beta\ge2\tau/3$.** We have
$4v_i\ge\beta+8\alpha_i/5-\tau$ for each index. For an index
that is not large this follows from the third bound of (1).
For a large index use the first bound and $\beta+2\alpha_i/5\ge\tau$.
Thus $G\ge8/5-3\tau-(1-4r)\beta$. Weight this by $2+4r$
and the first bound of (3) by $1-4r$. This gives
$3G\ge26/5-8r/5-12(1-r)\tau=12\Delta$.

It remains to consider $\beta<2\tau/3$ with at least one large
index. Every large index gives $4v_i\ge\beta+\tau/3$ by (1).

**Two large indices.** Here
$G\ge2\tau/3-(1-4r)\beta\ge8r\tau/3\ge2\Delta$, since
$\tau\ge13/30$ implies $\Delta\le3r/10$.

**One large index.** Let it be $i=1$. We have the two bounds

$$
 G\ge\tau/3-(1-4r)\beta,\qquad
 G\ge 8/5-7\tau/2+(4r-1/4)\beta.                                \tag{4}
$$

For the second, blend the doubled first inequality of (1) for
index 1 with the third, with weights $3/4$ and $1/4$. This gives
$4v_1\ge7\beta/4+8\alpha_1/5-3\tau/2$. Use the third inequality
for the other two indices and add.

If $r\le1/16$, substitute the upper bound $2\tau/3$ for $\beta$
in the second bound of (4), obtaining
$G\ge8/5-(11-8r)\tau/3$. At $\tau=\tau_0$ this right side is

$$
 \frac{1+4r-32r^2}{90(1-r)}>0.
$$

For $\tau$ below $\tau_0$ the bound increases by
$(11-8r)(\tau_0-\tau)/3\ge2\Delta$.

If $r\ge1/16$, weight the two bounds in (4) by $4r-1/4$ and
$1-4r$. This gives

$$
 \frac34 G\ge \frac85(1-4r)-\frac{43-184r}{12}\tau .
$$

At $\tau=\tau_0$ the right side equals
$(17-316r+1568r^2)/(360(1-r))$, which is positive since
$392(17-316r+1568r^2)=(784r-79)^2+423$.
As $(43-184r)/9\ge2(1-r)$ throughout this range, the bound for
$G$ increases by at least $2\Delta$ below $\tau_0$. This proves (2).

## 4. The obstruction at the endpoint

For $13/30\le\tau\le1/2$ put $\alpha_i=1/3$, $v_i=1/10$ and
$\beta=\tau-2/15$ as in
[the boundary example](general-windows.md#8-what-the-inequalities-alone-permit).
These satisfy (1), $2v_i<\beta$ and $2(v_i+v_j)\ge\beta$ for
each pair. They give exactly

$$
 S-(1-r)\beta=\Delta .
$$

Consequently, even with $\sigma=0$ this system cannot force a
strict saving at $\tau=\tau_0$ or above. It gives no example
of actual polynomials or primes violating the desired estimate.

The [Lean verification](../../../lean/GrossCrossings/Directional/OptimalWindow.lean)
takes the four estimates in (1) for each group as hypotheses.
It checks (2) in `three_groups`, absorption of the moment loss
in `saving`, the exact identity for this example in `endpoint`,
and the obstruction above the threshold in `barrier`.
The analytic estimates and the reduction from prime counts to
these inequalities are paper proofs.
