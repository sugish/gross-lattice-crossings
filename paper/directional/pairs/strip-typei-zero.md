# The constant rounding mode above exponent three eighths

Use [the single-row notation](strip-balanced-i.md) with
$\eta=1/1000$, $H=R^{2-\eta}$, $q\asymp R^4$, and **replace
$C_r(j)$ by one everywhere**, including in the comparison mass $M_r$.
Thus $M_r\sim H^2$. In this note only, the row is taken before the
rounding test. We prove (1) of that note with

$$
       D_*=(2R^8)^{0.38}\asymp R^{3.04}
$$

in place of $D$, for some fixed $\delta>0$. Equivalently the same
relative saving holds for the constant Fourier mode of $C_r$ by
multiplying both sequences by its mean. This does not estimate
the nonconstant modes. In particular it gives no conclusion about
prime values of the original construction.

## 1. Reductions and the completed sums

Let $e(x)=\exp(2\pi i x)$, $e_f(x)=e(x/f)$. First use smooth
weights $V_1(j/H),V_2(l/H)$ supported as in the single-row
argument, with derivatives of order $i$ bounded by $O_i(R^{i\epsilon/2})$.
We may take $\epsilon>0$ arbitrarily small. For $(m,2q)=1$ consider

$$
 E_m=\sum_{j,l}V_1(j/H)V_2(l/H)
       \left(\mathbf1_{m\mid 3q^2+4q(j-l)-4j^2}-1/m\right).
$$

We show
$$
          \sum_{\substack{m\le D_*\\(m,2q)=1}}|E_m|
                    \ll H^2 R^{-0.025}.                 \tag{1}
$$

Use the Fourier transform with negative sign. The allowed
$l$ form a single class
$3q\overline4+j-\bar q j^2\bmod m$.
Poisson summation in $l$ gives a factor $H/m$, and its zero
frequency contributes the subtracted term up to an error smaller
than any prescribed negative power, by smooth summation of $V_2$.
For a nonzero frequency write it as $g a$, $g$ its gcd with $m$,
and put $m=g f$. Then $(a,f)=1$. The phase over $j$ is
$e_f(a(3q\overline4+j-\bar q j^2))$.
Completing this sum modulo $f$ introduces $b\in\mathbb Z$ and a
linear twist $e_f(bj)$, with weight $\widehat V_1(bH/f)$.
Completing the square modulo the odd $f$ gives the phase

$$
 e_f(\overline{4a}\,G_{a,b}),\qquad
 G_{a,b}=q(4a^2+2ab+b^2).
$$

Indeed the constant is $3qa/4+q(a+b)^2/(4a)$ modulo $f$.
The unit quadratic Gauss multiplier is the Jacobi symbol
$(-\bar q a/f)$ times a unit complex number depending only on
$f$, as in [the two Poisson expansions](strip-mean.md#2-completing-the-two-smooth-variables).
Consequently
$$
 E_m=\frac{H^2}{m}\sum_{gf=m}\frac{\epsilon_f'}{\sqrt f} S_f
      +O(R^{-100}),
 \qquad |\epsilon'_f|=1 ,
$$
where
$$
 S_f=\sum_{\substack{a\ne0,\ b\in\mathbb Z\\(a,f)=1}}
 \widehat V_2(aH/f)\widehat V_1(bH/f)
 \left(\frac a f\right)e_f(\overline{4a}\,G_{a,b}).
$$
The expression for $S_f$ continues to make sense for all odd $f$,
including those with $(f,q)>1$. For $U\le f<2U$ truncate both
variables at $A=2R^\epsilon U/H$ in absolute value. Smooth decay
makes the total tails negligible to any power. Thus we need only
$A\ge1$, and we may assume $H/(2R^\epsilon)\le U\le D_*$.

It suffices to prove
$$
       \mathcal M=\frac1U\sum_{\substack{f\sim U\\ f\ {\rm odd}}}
                         |S_f|^2 \ll U R^{-0.06}.          \tag{2}
$$
Indeed after absolute values and summing $1/g$ the cost relative
to $H^2$ per block is $O((\log R)(\mathcal M/U)^{1/2})$ by
Cauchy–Schwarz. We enlarge to all odd $f$ only inside this positive
bound. This proves (1) after summation over the dyadic blocks.

## 2. A complete-sum bound

For a pair of nonzero $a,a'$ set
$d=4|aa'|$ and let $\chi(x)=(aa'/x)$ for odd $x$ coprime to $d$.
This is a real character on units modulo $d$, by quadratic
reciprocity. Write $\operatorname{sf}(n)$ for the squarefree part,
so $n/\operatorname{sf}(n)$ is a square. Uniformly in the integers
$h,B$, let
$$
 K(h,B)=\sum_{x\bmod d}^{*}\chi(x)e_d(hx+B\bar x).
$$
We use
$$
 |K(h,B)|\ll d^{1/2+o(1)}(h,d),\qquad
 |K(0,B)|\ll d^{1+o(1)}\operatorname{sf}(|aa'|)^{-1/2}.
                                                        \tag{3}
$$
Here $o(1)$ in the exponent may also be read as an extra
$R^{o(1)}$ factor. The second bound follows on inverting $x$,
since the conductor $c$ of $\chi$ contains every odd prime in
$\operatorname{sf}(|aa'|)$. For the character induced from the
primitive character modulo $c$, insert inclusion-exclusion at
the primes dividing $d$ but not $c$. Each resulting complete
sum is at most $(d/c)\sqrt c$ by grouping into periods modulo
$c$ and using the primitive Gauss sum, with the trivial character
modulo one included.

For the first bound we give details to allow all repeated factors.
Use CRT. At an odd $p^k\parallel d$ the twist is the Legendre
symbol to the $k$th power. At $2^k$ it factors through a modulus
at most eight. Write $u$ for the exponent of $p$ in $(h,B,p^k)$,
with the local coefficients rescaled by units under CRT.
If $u=k$ the trivial bound suffices. Otherwise divide the
coefficients and modulus by $p^u$. The local sum vanishes if
the character does not descend, and otherwise there is a factor
$p^u$ outside the reduced sum. Put $l=k-u$.

For $l=1$ and $u\ge1$ the trivial bound $p$ on the reduced sum
suffices since $p^{u+1}\le p^{k/2}p^u$ for $k\ge2$.
For $k=l=1$ and odd $p$ the twist is the Legendre symbol.
If $p\mid h$ use the trivial bound. Otherwise the sum as a function
of $B$ is a constant of modulus $\sqrt p$ times
$\sum_{z^2=4hB\bmod p} e_p(z)$. Indeed their unnormalized finite
Fourier transforms at $v\ne0$ are respectively
$p(v/p)e_p(h/v)$ and $(-v/(4h)\mid p)\mathcal G_p e_p(h/v)$,
with $\mathcal G_p$ the ordinary Gauss sum of modulus $\sqrt p$.
Both transforms vanish at zero. This proves the required bound.

For $l\ge2$ and odd $p$ write the reduced phase as
$F(x)=h_0x+B_0/x$ with at least one coefficient a unit.
If $l=2s$ write $x=y+p^s z$, $y$ a unit modulo $p^s$.
Summing $z\bmod p^s$ forces $F'(y)=0\bmod p^s$. This has
at most two solutions, and requires both coefficients to be units.
If $l=2s+1$ with $s\ge1$, use the same expression with
$z\bmod p^{s+1}$. The expansion is
$F(y)+p^s F'(y)z+p^{2s}B_0 z^2/y^3\bmod p^{2s+1}$.
The multiples of $p$ in the decomposition of $z$ force the same
condition on $y$ and give $p^s$ times a quadratic Gauss sum
modulo $p$ of modulus $\sqrt p$. Thus the reduced bound is
$2p^{l/2}$. At two, bounded $l\le5$ costs a constant factor.
For $l\ge6$ write $x=y+2^{\lceil l/2\rceil}z$.
The twist is constant in $z$, and the derivative condition
modulo $2^{\lfloor l/2\rfloor}$ has at most four unit solutions.
Counting lifts gives $O(2^{l/2})$. Since $p^u\mid h$, multiplying
these bounds proves (3).

## 3. Nearby dual variables and Poisson in the modulus

Separate the signs of $a$ and use dyadic groups $|a|\asymp A_0$
where $1\le A_0\ll A$. Set $\lambda=R^{-0.41}$. Partition the
$a,b$ rectangle into $O(\lambda^{-2})$ boxes of side lengths
at most $\lambda A_0,\lambda A$. Bound the square of the sum
by the sum of squares over boxes times their number, absorbing
the dyadic losses into $R^{o(1)}$. Within each square majorize the
$f$ interval by a smooth nonnegative cutoff on $[U/2,3U]$.
Keep the same truncation throughout the enlargement.

For a pair in one box set
$$
 \Phi(a,b)=G_{a,b}/(4a),\qquad
 \mathcal F=1+|\Phi(a,b)-\Phi(a',b')|/U .
$$
The gradient bound gives
$$
               \mathcal F\ll 1+\frac{q A^2\lambda}{A_0 U}.
                                                        \tag{4}
$$
Both fractions $\Phi$ have denominators dividing $d$ from
Section 2. By reciprocity the product of phases equals
$$
 e\left(\frac{\Phi(a,b)-\Phi(a',b')}{f}\right)e_d(B\bar f),
 \qquad B=-d(\Phi(a,b)-\Phi(a',b')).
$$
The two Jacobi symbols multiply to $\chi(f)$. Their support and
the oddness condition are exactly $(f,d)=1$. Poisson summation
over $f$ now gives, in the normalized mean for this pair, terms
$d^{-1}K(h,B)$ times integrals with phase
$$
 \frac{\Phi(a,b)-\Phi(a',b')}{Uy}-\frac{hUy}d,
 \qquad 1/2\le y\le3 .
$$
The $i$th amplitude derivatives are $O_i(R^{i\epsilon})$ by
the Fourier truncation and the bounded moments of the weights.
Every integral is $\ll R^{O(\epsilon)}\mathcal F^{-1/2}$
by the second derivative test when $\mathcal F\ge2$ and trivially
otherwise. Repeated integration by parts discards
$|h|> R^{4\epsilon}d\mathcal F/U$ at negligible cost, including
the sum of the tails. Thus by (3) the total cost per pair is at most
$$
 R^{O(\epsilon)+o(1)}
 \left(\frac{\sqrt{d\mathcal F}}U+
       \frac{\mathcal F^{-1/2}}{\sqrt{\operatorname{sf}(|aa'|)}}\right).
                                                        \tag{5}
$$
For nonzero modes use $\sum_{1\le h\le Z}(h,d)\le Z\tau(d)$,
valid also for $Z<1$. The second term is for $h=0$.

## 4. Summing (5)

For the first term one factor $\lambda^{-1}$ from partitioning
a coordinate cancels against the length of the interval available
to its partner, provided that length is at least one.
In all cases the number of pairs in common boxes, multiplied by
the Cauchy loss, is at most
$$
 \ll \lambda^{-2} A_0 A(1+\lambda A_0)(1+\lambda A)
 \ll (A+\lambda^{-1})^2 A^2 .
$$
Thus by (4) the first term contributes to $\mathcal M/U$ at most,
up to $R^{O(\epsilon)+o(1)}$,
$$
 \frac{(A+\lambda^{-1})^2 A^2}{U^2}
 \left(A+\sqrt{q A^3\lambda/U}\right).                  \tag{6}
$$

For the second term drop the same-box restriction.
For each $a,b,a'$ we have
$$
 \sum_{|b'|\le A}\mathcal F^{-1/2}
       \ll R^{o(1)}(1+\sqrt{U A/q}).
$$
Indeed $\Phi(a',b')=q(3a'^2+(b'+a')^2)/(4a')$.
The number with $\mathcal F\le Z$ is
$O(1+\sqrt{Z U A/q})$ by counting integers whose square lies in
an interval, then sum dyadically. Also
$$
 \sum_{|a|,|a'|\asymp A_0}
      \operatorname{sf}(|aa'|)^{-1/2}\ll R^{o(1)} A_0 .
$$
To see this write $|aa'|=s j^2$ with $s$ squarefree.
Use the divisor bound, then sum $s^{-1/2}A_0/\sqrt s$
over $s\ll A_0^2$. Including the Cauchy loss, this second
contribution to $\mathcal M/U$ is at most
$$
        R^{O(\epsilon)+o(1)}
        \frac{\lambda^{-2}A^2}{U}(1+\sqrt{U A/q}).     \tag{7}
$$

Substitute $A=2R^\epsilon U/H$ in (6) and (7).
Both bounds increase with $U$. At $U\asymp R^{3.04}$,
$A\asymp R^{1.041+\epsilon}$, $q\asymp R^4$.
Ignoring $O(\epsilon)+o(1)$ in the exponents, the two terms in
(6) give $5(1.041)-2(3.04)=-0.875$ and
$3(3.04)+2-0.205-(11/2)(1.999)=-0.0795$.
The larger term of (7) gives
$0.82+2(1.041)-3.04+(3.04+1.041-4)/2=-0.0975$.
This proves (2) for sufficiently small fixed $\epsilon$.

## 5. Completing the interval estimate

Apply (1) on each product of two smooth cells of width
$R^{-\epsilon/2}$ in the input variables $j/H,l/H$.
A nonnegative partition of unity with bounded overlap costs
$O(R^\epsilon)$ cells and preserves the derivative hypotheses.
Each $m$ may use its own interval in the output variable.
For cells meeting its endpoints, positivity bounds the cut mass by
the full divisible mass, so the same sum of absolute errors is enough.
At a fixed $j$ the possible $l$ in these cells lie within
$O(H R^{-\epsilon/2}+1)$ integers per endpoint because
$(N-3q^2)/(4qH)=j/H-l/H-(H/q)(j/H)^2$.
Hence the additional cost of the comparison masses after division
by $m$ and summation is $O(H^2R^{-\epsilon/2+o(1)})$.

The unrestricted distribution and the comparison sum now agree
to the required accuracy by
[the same interval calculation](strip-balanced-i.md#3-the-interval-maximum)
with $C_r=1$. In particular the shift contributes
$O(H^2(H/q+1/H))$ before division by $m$, and the smooth progression
error summed over $m$ costs $O(D_* M_r/Y_r)$.
Even $m$ contribute nothing, and the
[common-divisor estimate](strip-balanced-i.md#1-the-main-mass-and-common-divisors)
still applies because it counts all relevant divisors at once.
Fixed powers of $\tau(m)$ cost only $R^{o(1)}$ throughout.
These bounds prove the claimed maximal estimate.

The fixed-row mass in this statement is compared to the smooth
window on the class $3\bmod4$. Neither a dense constant comparison
across rows nor the other rounding frequencies follows from
this estimate alone.
