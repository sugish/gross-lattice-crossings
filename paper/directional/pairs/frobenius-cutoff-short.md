# A four-endpoint proof of the first-return inequality

This gives a short alternative to the subdivision in
[§4 of the extremal-tail proof](frobenius-cutoff.md).
The algebra below is checked in
[Lean](../../../lean/GrossCrossings/Directional/FrobeniusCutoff.lean),
namespace `GrossCrossings.Directional.FrobeniusCutoff`.
It uses the peak and interval estimates obtained from the probability
law. The derivation of those estimates and the variational argument
are separate analytic inputs.

## 1. A stronger inequality

Use the notation of the extremal-tail proof, in particular
$0<p\le1/4$, $a\le1/2$, $y=2H/(3a)\ge36/25$ and $C=14/25$.
We work first with $H\le11/4$. Define

$$
 c(y)=\frac16\left(\frac1y+\frac1{3y-2}\right),\quad
 d(H)=H-1-(H-2)_+^2/2,\quad
 m(H)=\min(1,2H/3).
$$

Then $Hc(y)=a/3+a^2/(12(H-a))$.
The peak estimate (4) gives

$$
 Hp>\frac9{50}\frac{1-p}{1-2p}
 \ \ge\ \frac{17}{100}+\frac8{25}p .                       \tag{9}
$$

The last bound is the tangent at $p=1/8$.
For a variable $z$ put

$$
 G(y,z)=(1+3y/2)p-1+C(d(H)-Hc(y))+\frac{63}{50}m(H)z .
$$

We prove $G(y,\psi(y))>0$. Multiplying (8) by $3y/4$, and using
$R\ge C(d(H)-Hc(y))$, shows this suffices for a contradiction.

## 2. Three lines under the slice integral

The following lines $\ell$ minorize $\psi$ on the indicated intervals.

| Interval | $\ell(y)$ |
|---|---|
| $[36/25,17/10]$ | $11/15-y/4+(19/10-y)/12$ |
| $[17/10,13/5]$ | $11/15-y/4$ |
| $[13/5,76/25]$ | $(441/2500)(76/25-y)$ |

Indeed $J(v)=0,v^3/6,v/2-1/3$ on the successive pieces cut at
$0,1$. On the first interval put $u=2-y$. The desired inequality
reduces to $(u+2/5)^3-2u^3\ge u-1/10$.
The difference is decreasing, with derivative $-3(u-2/5)^2-1/25$,
and positive at $u=14/25$. On the second interval the only extra
inequality is $J(12/5-y)\ge2J(2-y)$. If $y\ge2$ the right side
vanishes, and otherwise $12/5-y\ge2(2-y)$ with both arguments
in $[0,1]$. On the third interval $\psi(y)=(18/5-y)^3/12$, and
the indicated line is its tangent at $y=69/25$.

On each interval $G(y,\ell(y))$ is concave in $y$ by convexity
of the two reciprocals in $c(y)$. It is enough to prove strict
positivity at both endpoints of each line. For $y\ge76/25$ use
$\psi\ge0$ and monotonicity of $G(y,0)$, starting where the last
line has height zero.

## 3. The endpoint check

At a fixed endpoint $y$ with $z=\ell(y)$ we have
$G(y,z)\ge A p+B H+D$ with $A=1+3y/2$ and the following coefficients.

| Range of $H$ | $B$ | $D$ |
|---|---|---|
| $H\le3/2$ | $C(1-c(y))+(21/25)z$ | $-39/25$ |
| $3/2\le H\le2$ | $C(1-c(y))$ | $(63/50)z-39/25$ |
| $2\le H\le11/4$ | $C(5/8-c(y))$ | $(63/50)z-57/50$ |

Only the last row uses a lower bound, namely $d(H)\ge5H/8-1/4$.
For all six endpoint evaluations and three rows, substitution gives

$$
 A>0,\qquad B>0,\qquad (D+8B/25)^2<4AB(17/100).
$$

These are rational comparisons. By (9) it follows that

$$
 p(Ap+BH+D)\ge Ap^2+(D+8B/25)p+17B/100>0.
$$

This proves the stronger inequality. The Lean lemma `no_first_return`
concludes the strict reverse of (8). The theorem
`return_expression_pos` also handles $H\ge11/4$ by (7) as in
the original proof. From $3p\le P\le1-p$, the peak-height bound
$9/25<2Hp-2Hp^2/P$, (6), (7) and $A(3b)\ge0$, it gives

$$
 0<2p+3A(b)-4A(H)+A(3b),
$$

contradicting the first-return identity (5).
