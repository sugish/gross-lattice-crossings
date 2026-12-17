# A signed comparison of three disjoint composite sums

Keep the rows of [the rough correlation test](cross-rough-sieve.md)
at $\kappa=0.24$. Put $X=2P$, $L=\log X$, $Y=X^{0.62405}$ and
$N=\lfloor P^{0.029}\rfloor$. Divide the rows by cumulative input
mass into $N$ groups $i$ of mass
$\mathcal M/N+O(\max_r M_r)$, as in
[the two-sided bounds](cross-right-columns.md).
Use $h=1$ throughout, or the optional nonnegative weight in Section 3.

For $a\in\{1,3,5\}$ let $\mathcal E_a$ consist of entries
$e=(r,p,a,w)$ with
$$
 p\ {\rm prime},\quad 1\le w\le Y,\quad (w,30)=1,\quad
 n=apw,\quad A_{r,n}>0,\quad(n,q(r))=1.
$$
For $a=1$ require also $w>1$. Put
$$
 t_e=\frac{a\,h(w)\log p}{\mathcal M}A_{r,n},\qquad
 C=2\sum_{\substack{w\le Y\\(w,30)=1}}\frac{h(w)}w .
$$
Here $A_{r,n}$ is the [unnormalized input weight](strip-balanced-i.md).
All labels $p$ exceed $X^{0.3759}$ for large $P$, since
$p>P/(5Y)$. Thus all three sets use composite integers, distinguished
by their divisibility by three and five. The cutoff is common in
$w$, so the corresponding cofactors $v=aw$ have different endpoints
$aY$. An integer can have several labelled entries in one set.

Call two entries good when $q(r),q(r'),n,n'$ are pairwise coprime.
For $a=1,3$ form the positive sums
$$
 T_a=N\sum_i\ \sum_{\substack{e\in\mathcal E_5,\ e'\in\mathcal E_a\\
                         e,e'\ {\rm in}\ i,\ {\rm good}}}t_e t_{e'}.
$$
Let $b_i$ denote the prime mass in group $i$, with the same
normalization as $t_e$ at $a=w=1$. Thus $\sum_i b_i=d_1$ in
[the prime columns](cross-cm-prime.md).

**Proposition.** For every fixed $A>0$, uniformly for every
$e\in\mathcal E_5$ in group $i$,
$$
 \sum_{\substack{e'\in\mathcal E_3\ {\rm in}\ i\\e,e'\ {\rm good}}}t_{e'}
 -
 \sum_{\substack{e'\in\mathcal E_1\ {\rm in}\ i\\e,e'\ {\rm good}}}t_{e'}
             = b_i+O_A(L^{-A}/N).                                   \tag{1}
$$
Consequently
$$
                          T_3-T_1=C d_1+O_A(L^{-A}).                 \tag{2}
$$
For $h=1$, $C=(8/15)\log Y+O(1)$. Thus a fixed positive lower
bound on $(T_3-T_1)/C$ on a subsequence is equivalent to a fixed
positive lower bound on $d_1$ on a subsequence. There is no
positive margin established here. Even exact cancellation of the
part varying with the first entry in (1) would leave the same
unknown group mass. The comparison avoids the quadratic term in
the prime mass in the earlier two-sided bounds.

## 1. Matching the multiples before excluding the prime column

Write $\alpha_r=M_r/\mathcal M$ and use
$d_{r,v}=\sum_p(\log p)A_{r,pv}\mathbf1_{(pv,q(r))=1}/\mathcal M$.
For each of the three fixed endpoints $aY$ we have, uniformly in
each row and for every fixed $A,B>0$,
$$
 \sum_{\substack{m\le X^{0.00005}\\m\ {\rm odd}}}\tau(m)^B
 \left|\sum_{\substack{v\le aY\\m\mid v\\v\ {\rm odd}}}
                 (d_{r,v}/\alpha_r-2/v)\right|\ll_{A,B}L^{-A}.       \tag{3}
$$
Use the [first moment on multiples](cross-weighted-prime.md#1-a-first-moment-on-multiples)
with $\delta=0.00005$. Replacing its endpoint $Y$ by $aY$ keeps
the omitted prime-power labels $u<n/(aY)$ within
$mu\le X^{0.376}$. The moving logarithm now gives
$\log(aY/m)+\gamma+\log2$, precisely the odd harmonic main term
up to $O(m/(aY))$ before division by $m$. The lower cutoff for the
retained powers is still $P/(aY)\gg X^{0.37595}$.
For row uniformity only the largest squares in that proof need care.
For $p>P^{0.4}$ and $p^kv\le X$ with $k\ge2$ one has $k=2$ and
$v\ll P^{0.2}$. The fixed row interval $p^2v=Z_r+O(Y_r)$ gives
$O(1+P^{0.249875}/\sqrt v)$ choices for $p$ per $v$.
The sum is $O(P^{0.349875})$, saving a power against
$M_r\asymp P^{0.499625}$ by bounded weights and distinct inputs.
Logarithms and fixed divisor powers cost $P^{o(1)}$, proving (3).

Temporarily restore $w=1$ for $a=1$. For each odd $d$ let
$D_{i,a}(d)$ denote the resulting sum of $t_e$ in group $i$
over $d\mid w$. Put $D=X^{0.000005}$ and
$\alpha_i=\sum_{r\ {\rm in}\ i}\alpha_r$. We claim
$$
 \sum_{\substack{d\le D\\d\ {\rm odd}}}
 \left|D_{i,a}(d)-
     2\alpha_i\!\!\sum_{\substack{w\le Y,\ d\mid w\\(w,30)=1}}
                   h(w)/w\right|\ll_A L^{-A}/N .                    \tag{4}
$$
Indeed write $h(w)=\sum_{l\mid w}c_l$ with $c_1=1$ and all
other $c_l=0$ for the unweighted version. We also allow
$|c_l|\le\tau(l)^2$ on odd $l\le X^{0.00004}$, zero elsewhere.
On odd $w$, insert $\sum_{j\mid(w,15)}\mu(j)$.
For fixed $d,l,j$ the condition on $v=aw$ is exactly divisibility
by $m=a[d,l,j]$, **including** any common primes with $a$.
This is at most $75X^{0.000045}<X^{0.00005}$ for large $P$.
The multiplicity with weights is bounded by a fixed divisor power
since $d,l,j$ divide $m$. Thus (3) applies, and the main terms
are identical for every $a$ because $2a/v=2/w$. This proves (4)
also when $d$ is not coprime to $15$, in which case both sides
inside the absolute value vanish.

## 2. Good partners of one fixed entry

Fix $e\in\mathcal E_5$ in group $i$, and write $w_*$ for its
value of $w$. First restrict the other entries only by
$(w,w_*)=1$. Before excluding the prime column, the difference
in (1) with this restriction equals
$$
           \sum_{d\mid w_*}\mu(d)\big(D_{i,3}(d)-D_{i,1}(d)\big).
$$
The part $d\le D$ costs $O_A(L^{-A}/N)$ by (4). This uses a sum
of absolute errors over all small $d$, so there is no loss from
the number of divisors of $w_*$.

For any fixed $m\le 2P$, the entries of either set in group $i$
whose integer is divisible by $m$ have total mass at most
$$
               \frac{P^{o(1)}}N(1/m+P^{-0.3746875}).                \tag{5}
$$
Indeed the unit condition eliminates rows with $(m,q(r'))>1$.
In each remaining row use the [individual bound](high-count.md)
with error $O(P^{o(1)}\sqrt H)$, and sum the row masses.
All labels and divisor weights at an integer cost $P^{o(1)}$.
This controls the part $d>D$ by applying (5) to each of the
$P^{o(1)}$ divisors of $w_*$ separately, giving a power saving
relative to $1/N$. Now excluding $w=1$ on the $a=1$ side contributes
exactly $+b_i$, because $1$ is coprime to $w_*$.

It remains to impose all other good-pair conditions.

* The fixed $q(r)n$ has $O(\log P)$ prime divisors. For any of them
  to divide $q(r')$ it must exceed $P^{0.03}$ by the row selection.
  Each such prime permits $O(1+P^{1/8}/\ell)$ rows by
  [the quartic root count](cross-quartic.md). Even using all groups,
  their total entry mass is $O(P^{-0.03+o(1)})$, since each row
  has mass at most $P^{-1/8+o(1)}$. This saves a power relative
  to $1/N$ and also excludes $r'=r$.
* Any prime shared by $q(r)$ and the partner integer exceeds
  $P^{0.03}$. Any remaining prime shared by the two integers has
  to be one of their large labels. Indeed the factors $3,5$ are
  separated by $(w,30)=(w_*,30)=1$, and $(w,w_*)=1$ is already
  imposed. Apply (5) to the primes of $q(r)n$ above $P^{0.03}$.

These bounds hold for every fixed first entry, including when its
cofactor has many small prime factors. This proves (1).
By (4) at $d=1$ the first entries have total mass
$\alpha_i C+O_A(L^{-A}/N)$ in each group.
Since $N\alpha_i=1+O(P^{-0.096+o(1)})$, $C=O(L)$ and
$\sum_i b_i\le\log X$, summing (1) with the weights $Nt_e$
proves (2) after increasing $A$ in the intermediate estimates.

## 3. Bounded total mass and the limitation of the test

The [odd Selberg square](cross-weighted-prime.md#2-an-explicit-weight-and-its-harmonic-mass)
at $z=X^{0.00002}$ meets the coefficient conditions in (4),
has $h(1)=1$ and is nonnegative. In this option $2\le C=O(1)$,
by its unrestricted odd harmonic mass formula. In both options
the ratio in (2) may equivalently use the observed total mass of
$\mathcal E_5$ in place of $C$, to the same precision.
In particular the zero threshold in (2) compares two sums of
composite pairs alone. To deduce prime mass one still needs a
strict positive excess beyond the errors. Equation (1) explains
why averaging away the dependence on the first entry by itself
cannot supply that excess.

[CrossDilates.lean](../../../lean/GrossCrossings/Directional/CrossDilates.lean)
checks the Möbius expansion of coprimality, the correction at one,
divisibility under dilation and the summed error inequality.
The estimated sizes of the errors are analytic inputs.

## 4. Calibrating a prime cutoff for a power saving

In the three composite sums keep $h=1$
and the original first entries $\mathcal E_5$. For the two partner
sets **replace** $w\le Y$ by $p>H_a$. Take $H_1=X^{0.37595}$
and include primes in descending order from $H_1$ until their sum
of $(\log p)/p$ first reaches $\log3$. Put $H_3$ half a unit below
the last prime. The prime number theorem gives $H_3\sim H_1/3$,
so every tested prime still exceeds $X^{0.3759}$ for large $P$.
The last step costs $O(L/H_1)$, and higher powers in this interval
cost $O(L^2/\sqrt{H_1})$ by summing the geometric tails separately
at primes below and above $\sqrt{H_3}$. Thus
$$
 \sum_{H_3<u\le H_1}\Lambda(u)/u=\log3+O(P^{-0.18}).
$$

At odd modulus $m\le X^{0.00005}$ in one row, sum the weights of
prime labels $p>H_a$ with $m\mid n/p$, including the unit condition,
before multiplying by $a$, and normalize by $M_r$. The result is
$$
 \frac{\log(Z_r/m)-\sum_{u\le H_a,\ u\ {\rm odd}}\Lambda(u)/u}{m}
                        +e_{r,a,m},\qquad
 \sum_m\tau(m)^B|e_{r,a,m}|\ll_B P^{-c}
$$
for some $c>0$. Indeed with all von Mangoldt labels the answer
at $m\mid n$ uses $\log(n/m)$, and $\log n=\log Z_r+O(P^{-0.250125})$
on the row. Subtract the labels $u\le H_a$ by maximal Type I at
$mu\le X^{0.376}$, with divisor multiplicities absorbed as in
[the multiples proof](cross-weighted-prime.md#1-a-first-moment-on-multiples).
The same prime-power removal, using the rowwise large-square bound
in Section 1 of the composite comparison, saves a power here too.
No prime number theorem error enters this formula.

Putting $m=ak$ and multiplying by $a$, the main terms for $a=3,1$
now differ by $O(P^{-0.18}/k)$, uniformly in the row. In the
small-divisor argument take $k=[d,j]$, $d\le X^{0.000005}$,
$j\mid15$. Thus the difference of the two restored sums saves a
power after summation in $d$. All large-divisor and bad-partner
estimates already save powers, so (1) of the composite comparison
holds with error $O(P^{-c'}/N)$ for some $c'>0$.

In particular, denote by $T_{a,i}$ the part of the modified $T_a$
in group $i$ and by $A_i$ the mass of its first entries $\mathcal E_5$.
Each $A_i>0$ by (4) of the composite comparison. Averaging the
pointwise identity with the observed masses gives
$$
                  \sum_i\frac{T_{3,i}-T_{1,i}}{N A_i}
                            = d_1+O(P^{-c'}).
$$
This keeps a zero threshold and uses only composite entries in
the comparison. The strict positive excess is still open.

The same calibration without the anchor also recovers $d_1$:
use only $d=1$, $j\mid15$ before removing $w=1$. This makes
the limitation explicit. Removing variation with the anchor and
improving the accuracy of the comparison still leave the mean
difference to be bounded from below.
