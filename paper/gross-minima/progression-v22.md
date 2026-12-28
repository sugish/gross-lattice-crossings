# A square-root saving by counting on progressions

**Proposition.** In [the weighted diagonal estimate (S1)](sharpen-v22.md#1-result)
one can take $K=\sqrt H$ for $4/7\le\beta\le6/7$. In particular the
[sparse shift conclusion](sharpen-v22.md#5-sparse-sets-of-shifts)
permits $R^{(1-\beta)/2-1/4000-\epsilon}$ ordinary or reciprocal
shifts per block pair. At $\beta=6/7$ the exponent before $\epsilon$
is $1/14-1/4000$. This does not bound the sum over unrestricted shifts.

We prove the estimate for the positive majorant (S2) directly. Put
$$
 h\asymp R^{-\beta},\quad H=Rh,\quad U=\sqrt{RH},\quad
 B=U^2,\quad T=H^2U,\quad K=\sqrt H,\quad Z_0=R/H^2 .
$$
In particular $H^{7/3}\ll R\ll H^7$ and $U\gg H^{5/3}$.
Use all primitive blocks $C=\left(\begin{smallmatrix}a&u\\u&b\end{smallmatrix}\right)$
in the prescribed box with $a,b=R+O(H)$ even and $u=O(U)$ odd.
Write $D=ab-u^2$ and $F=\operatorname{adj}C$. For a fixed smooth
compactly supported test and prescribed vector parity $\varepsilon$ let
$$
 A_C(j/D)=D^{-1}\sum_{v\equiv\varepsilon\ (2)}
    \phi(v/U)e\big((j/D)v^t Fv/2\big),\qquad e(z)=\exp(2\pi i z).
$$
The retained $0\le j<D$ have reduced denominator above $BH^\tau$
for fixed $0<\tau<1/3$. The second block has entries $a',b',x$
and minor $E$. Write $\lesssim$ for an upper bound allowing $R^{o(1)}$.
The assertion for (S2), with any fixed $c_1>0$, is
$$
 \sum_C\sum_{j\ {\rm retained}} |R A_C(j/D)|^4
 \sum_{\substack{C':\, E\ne D\\\|E j/D\|\le c_1/H}}\sqrt{(D,E)}
 \ \lesssim\ T^2H^2/K . \tag{P1}
$$
We use the [single-block fourth moment](near-v21.md#2-the-coefficient-fourth-moment-on-the-full-grid)
$\sum_j |R A_C(j/D)|^4\lesssim H^2$ on these labels.
As in (S1), the [permutation estimate](sharp-shift-v22.md#2-upper-bounds)
then also gives the bound after subtracting the permutation contribution.

## 1. Divisibility of the partner minor

Fix $D$. For $\ell=(D,E)$ the unweighted number of possible partners
is at most
$$
 \lesssim T\left(U^{-1}+\ell^{-1}+(H\sqrt\ell)^{-1}\right). \tag{P2}
$$
In fact the roots of $x^2\equiv a'b'\bmod\ell$ lie on $\lesssim1$
progressions of spacing at least $\ell/\sqrt{(a'b',\ell)}$.
At an odd prime power $p^e$ a zero target gives the multiples of
$p^{\lceil e/2\rceil}$. A target of valuation $2i<e$ gives at most
two classes modulo $p^{e-i}$ by division and lifting, and odd
valuations below $e$ give no roots. Combine by CRT. Moreover
$$
 \sum_{a',b'}\sqrt{(a'b',\ell)}
 \le \sum_{mn\mid\ell}\sqrt{mn}\,\#\{a':m\mid a'\}\#\{b':n\mid b'\}
 \lesssim H^2+H\sqrt\ell .
$$
For the first inequality split the gcd into two factors dividing
$a'$ and $b'$. For the last use $O(1+H/m)$ and $O(1+H/n)$, then
the divisor bound. This proves (P2).

Thus $\sqrt\ell$ times (P2) is $\lesssim T/K$ for
$K^2\le\ell\le U^2/K^2$. For $\ell>U^2/K^2$ there are $O(U^2/\ell)$
possible $E\ne D$, since $0<|E-D|\ll U^2$. Each has multiplicity
$\lesssim H$ by the $O(H)$ traces $v=a'+b'$ and
$(a'-b')^2+4x^2=v^2-4E>0$ with the two-squares bound.
The relative cost is now $\lesssim U/(H\sqrt\ell)\le1/K$.
The sum over $\ell\mid D$ costs only a subpower.

## 2. An inverse estimate that respects the progression

Put $\theta=j/D$ and
$$
 W=\min_{q\in\mathbb Z_{\ge1},\ c\in\mathbb Z}\max(q,BH|q\theta-c|).
$$
We show that if $W>H$ the partners with $\ell<K^2$ also cost
$\lesssim T/K$ in (P1) at this fixed label.
Fix any small $\epsilon>0$ and suppose the cost exceeds
$R^\epsilon T/K$. Split first by $\ell\mid D$, then by the class
$x_0\bmod\ell$ of $x$ with $0\le x_0<\ell$, grouping these classes
by $g=(x_0,\ell)$. For a given class,
$a'b'\equiv x_0^2\bmod\ell$ has $\lesssim H^2/\ell$ pairs of diagonals.
Indeed $\ell\le H$ and for each residue of $a'$ at most $(a',\ell)$
residues of $b'$ occur. There are at most $\ell/g$ classes in the group.
Set $V=U/\ell$. A group has $\lesssim T/(\ell g)$ candidates.
The number of choices of $(\ell,g)$ is $\lesssim1$, so some fixed
$a',b',x_0$ give $\gg V/Z$ integers $|n|\le c_2 V$ satisfying
$$
 \|f(n)\|\le c_1/H,\qquad
 f(n)=\alpha(n+x_0/\ell)^2-\theta a'b',\quad
 \alpha=\ell^2\theta,\quad Z=\frac{K R^{-\epsilon/2}}{\sqrt\ell\,g}.
$$
Here $x=x_0+\ell n$, $Z\gg1$, $\ell Z^2\le H R^{-\epsilon}$ and
$Z^2/V\ll R^{-\epsilon}H/U$. This grouping includes nonunit $x_0$.

**First approximation.** For fixed $0<\eta<\epsilon/4$, there is a
reduced $a_0/q_0$ with
$$
 q_0\ll R^\eta Z^2,\qquad
 \alpha=a_0/q_0+\delta,\qquad q_0HV^2|\delta|\ll R^\eta Z^2 .
$$
For clarity, square the normalized geometric sum of length
$L=\lfloor c_3 H\rfloor$ at $f(n)$ with $c_3>0$ sufficiently small.
It is bounded below on the given hits and the constant term costs
$O(V/H)=o(V/Z)$. Expanding, Cauchy gives
$V^2/Z^2\ll H^{-1}\sum_{1\le t<L}|\sum_n e(tf(n))|^2$,
where the inner sum runs over the whole interval. Grouping differences
and using divisor multiplicities for $m=2t|n-n'|$ yields
$$
 V^2/Z^2\lesssim V+H^{-1}\sum_{1\le m\ll HV}
       \min(V,\|m\alpha\|^{-1}).
$$
Use Dirichlet approximation with cutoff
$\lfloor HV^2/(Z^2R^\eta)\rfloor$. In lowest terms
$|q_0\alpha-a_0|\le\min(1/q_0,2Z^2R^\eta/(HV^2))$.
In blocks of $\lfloor q_0/2\rfloor$ consecutive indices the samples
are $1/(2q_0)$-separated for $q_0\ge2$. The sum is therefore
$\lesssim(1+HV/q_0)(V+q_0)$, also valid for $q_0=1$.
After division by $V^2$ the bound is
$\lesssim 1/V+1/q_0+q_0/(HV^2)$, forcing $q_0\ll R^\eta Z^2$
by taking the subpower losses smaller than $\eta/2$.

**Recovering the denominator of the linear term.** Let
$w=\ell/(\ell,2x_0a_0)$. Apart from a constant, the rational part of
$f$ is
$$
 \frac{a_0 w n^2+(2x_0a_0 w/\ell)n}{q_0w}.
$$
Since $w\le\ell$, both $q_0w/H$ and $q_0w|\delta|V^2$ are
$O(R^{\eta-\epsilon})$. Thus all hits have the **same** rational
residue modulo one. The polynomial in the numerator takes the
specified residue on $\lesssim\sqrt{q_0}$ classes modulo $q_0w$.
At primes dividing $w$ the linear coefficient is a unit and the
quadratic coefficient vanishes modulo the prime, giving one simple
root if any. Elsewhere the quadratic coefficient is a unit and
completion of the square gives the square-root bound. At two the
linear coefficient is even since $\ell$ is odd, so this completion
also works there with at most four unit roots at each power.

For this single residue the remaining condition confines $n$ to
$O(1)$ intervals of total length
$O(V\min(1,(H|\delta|V^2)^{-1/2}))$, taking the minimum as one for
$\delta=0$. Indeed the residual quadratic varies by $o(1)$, and
the inverse image of an interval of length $O(1/H)$ under
$\delta(n+x_0/\ell)^2$ has length $O((H|\delta|)^{-1/2})$.
Counting each progression in these intervals gives
$$
 1/Z \lesssim \sqrt{q_0}/V+
  (w\sqrt{q_0})^{-1}\min(1,(H|\delta|V^2)^{-1/2}).
$$
The first term is negligible by $Z^2/V\ll R^{-\epsilon}H/U$. Hence
$q_0w^2\max(1,H|\delta|V^2)\lesssim Z^2$.
Since $\ell/g\mid w a_0$, take $q=\ell g w q_0$ and
$c=g w a_0/\ell$. Then
$$
 W\le\ell g w q_0\max(1,H|\delta|V^2)
 \lesssim \ell g Z^2/w\le H R^{-\epsilon},
$$
a contradiction. This proves the stated bound for $W>H$.

## 3. A narrow arc at the source

Suppose $W\le H$. Choose a minimizing pair $(q,c)$, necessarily
coprime, and write $s=qj-cD$, $r=(q,D)=(q,s)$. The retained
denominator gives $s\ne0$. For a partner with $\ell=(D,E)<K^2$,
the integer $z=cE+s-nq$ satisfies
$|z+s(E-D)/D|\ll q/H$, so $|z|\ll W/H\ll1$.
For fixed $z,\ell$ the two congruences on $E$ fix at most one class
modulo $d_0=[q,\ell]$. For fixed $a',x$ the allowed $b'$ have
interval length $O(Hq/W)$ and are fixed modulo $d_0/(a',d_0)$ if
consistent. The length follows by taking the smaller of $O(H)$ and
$O(qD/(RH|s|))$. As $\sum_{a'}(a',d_0)\lesssim H+d_0$, the
weighted cost relative to $T$ is at most
$$
 \lesssim \sqrt\ell/H+(q,\ell)/(\sqrt\ell\,W)
 \le 1/K+\sqrt r/W .
$$
Only the second term with $r\ge(W/K)^2$ needs a new fourth-moment
estimate.

## 4. The supported nonzero products

Fix a dyadic band $Y\le W<2Y$ with $Y\le H$. Then $q\le2Y$,
$0<|s|\ll Y Z_0$. Write $M=|s|\sqrt h$. The finite Gauss sum
argument in [the support calculation](sharpen-v22.md#3-the-fourier-support-of-the-finite-sum)
still gives
$$
 |R A_C(j/D)|\ll \frac{\sqrt r}{|s|}(1+M+M^2/r),
$$
since its parameter $\lambda\asymp |s|H/q\gg1$ suffices for that
bound. For $M<r$ this is $\ll \sqrt r(1/|s|+\sqrt h)$.
At fixed $C$, sum its fourth power with weight $\sqrt r/Y$ over
$r\mid D$, $O(Y/r)$ choices of $q$, nonzero multiples $s$ of $r$
up to $O(YZ_0)$ and at most $r$ solutions $j\bmod D$ for each.
The cost is $\lesssim 1+Y^{5/2}h^2Z_0\ll 1+H^{5/2}/R\ll H^{3/2}$.

For $M\ge r$ the parameter $|s|H/q\gg h^{-1/2}$ now grows by a
power. On fixing $a,b,q,s$ and a progression $u\bmod q$ with a
fixed $c\bmod q$ that occurs, [the linear phase argument](off-diagonal-v22.md#1-a-linear-phase-in-the-block-entry)
gives, to negligible error,
$$
 R A_C(j/D)=\frac{\sqrt r}{|s|}
  \sum_{|m|\ll M} b_m(u/U)e(-u m_1m_2/(4qs)),\qquad
 \|b_m\|_{C^1}\ll1.
$$
Indeed completing the square in
$sU^2 x^t C^{-1}x/(2q)-U m\cdot x/(2q)$ gives
$-m^t C m/(8qs)$. Hold the finite Gauss sums fixed along the
progression. Their support is contained in one lattice coset of
index at least $r$. The $O(M)$ axis points cost $\ll\sqrt{rh}$ in
absolute value, so their weighted fourth moment obeys the previous
fixed-$C$ bound, now summed over all $s$. Split off this part before
taking fourth powers.

Only $O(1+M+M^2/r)=O(M^2/r)$ points of the support remain.
The nonzero product $m_1m_2$ has divisor multiplicity $\lesssim1$.
On stepping $u$ by $q$ the base denominator is $4|s|$ and
$M^2/|s|=|s|h\ll Y/H\le1$. Over one period, each product residue
therefore has multiplicity $\lesssim1$. Orthogonality bounds the
sum of squares of the inner nonaxis sum over the progression by
$$
 \lesssim (U/q+|s|) M^2/r.
$$
For the varying amplitudes integrate the first derivative and apply
the constant-coefficient estimate on each subinterval, then the
triangle inequality in $\ell^2$. The pointwise bound for the
nonaxis part after the prefactor is $\ll\sqrt r M^2/(r|s|)$.
Consequently the sum of fourth powers over one progression and
one class of $c$ is $\lesssim (U/q+|s|) M^2 h^2/r$.

There are at most $r$ choices of $c$ per progression. Also $r\mid D$
forces $u^2\equiv ab\bmod r$, so there are
$\lesssim(q/r)\sqrt{(ab,r)}$ eligible progressions. Multiplying this
by $r$ choices and the length bound $U/q+|s|$, then dividing by $U$,
costs at most $\lesssim(1+q|s|/U)\sqrt{(ab,r)}$. Averaged over
$a,b$ the square-root factor is $\lesssim1$ by the calculation for
(P2), since $r\le H$. Thus after division by $T$, the weighted cost
of the nonaxis part in this band is
$$
 \lesssim \sum_{(Y/K)^2\le r\le 2Y}
 \frac{\sqrt r}{Y}\frac Yr\frac{Y Z_0}r\,
 \frac{(Y Z_0)^2 h^3}{r}\left(1+\frac{Y^2 Z_0}U\right)
 \ll \frac{Y^3}{H^3}\min(1,K/Y)^3
        \left(1+\frac{Y^2\sqrt R}{H^{5/2}}\right).
$$
Here $\sum_{r\ge(Y/K)^2}r^{-5/2}\ll\min(1,K/Y)^3$ over positive
integers, and $Z_0h=1/H$. The last bound is at most
$$
 \ll K^3 H^{-3}\left(1+K^4\sqrt R/H^{5/2}\right)\ll H^{3/2}
$$
by $R\ll H^7$ and $Y\le K^2$. The other terms cost
$\lesssim H^2/K$ per source block by the single-block estimate.
Summing over sources proves (P1).
