# How often does each branch of the digit threshold occur?

The [arithmetic central limit theorem](lens-clt-v51.md) describes fluctuations of a threshold. It leaves a discrete question. Which of its two possible offsets occurs at a given exponent? For $p=3$ the smaller offset occurs 28,301 times among the first 100,000 exponents. Its limiting frequency is about $0.28301269719$.

This note concerns the **arithmetic test**. These frequencies have no asserted interpretation as frequencies of jumps in topological complexity. The [exact finite criterion](../lean/GrossCrossings/Directional/LensGamma60.lean) and nesting are proved in Lean. The counting argument for the density below is a paper proof.

## The finite criterion

Take any prime $p$, set $w=p-1$, and write $s_p$ for the digit sum in base $p$. With the [previous notation](../lean/GrossCrossings/Directional/LensOpt46.lean) put

$$
e(r)=s_p(wr)/w,\quad g(r)=r+e(r),\quad
K(A)=\min\{r\ge0:g(r)+1\ge A\},\quad
\gamma(A)=A-g(K(A)).
$$

The quotient defining $e$ is integral. The earlier digit formula gives $\gamma\in\{0,1\}$. The arithmetic here includes $p=2$ even when an application requires an odd prime.

**Proposition.** Fix $\delta\in\{0,1\}$ and $r\ge0$. Write $Z=wr$, $A=g(r)+\delta$ and set

$$
G_\delta(a)=1+\delta+\lfloor a/w\rfloor+\lfloor s_p(a)/w\rfloor,\qquad M_a=p^{G_\delta(a)}.
$$

Then $(K(A),\gamma(A))=(r,\delta)$ if and only if there is **no** integer $0\le a<Z$ with $Z\equiv a\pmod{M_a}$. Take the floors separately. The witness $a=Z$ is forbidden. For example $r=0,\delta=1$ gives the first exponent and survives the empty test.

**Proof.** Write $v=v_p$. Legendre gives $e(r)=r-v(Z!)$. The proposed block already reaches $A$, so it fails minimality exactly when some $1\le j\le r$ satisfies, for $t=wj$,

$$
V=v(Z!)-v((Z-t)!)=\sum_{b=0}^{t-1}v(Z-b)\ \ge\ 2j+\delta-1.
$$

Choose $a<t$ maximizing $v(Z-a)$. For $b\ne a$ in this window we have $v(Z-b)\le v(|a-b|)$. Thus

$$
V\le v(Z-a)+v(a!)+v((t-1-a)!).
$$

Put $j_0=1+\lfloor a/w\rfloor$. Then $j_0\le j$ and $v((t-1-a)!)\le\lfloor(t-1-a)/w\rfloor=j-j_0$. Since $G_\delta(a)+v(a!)=2j_0+\delta-1$, we obtain $v(Z-a)\ge G_\delta(a)$.

Conversely a witness $a<Z$ gives $1\le j_0\le r$. Choose $t=wj_0$. We have $a<M_a$ by $a<p^{1+\lfloor a/w\rfloor}$. For $b<a$, the inequality $0<a-b<M_a$ implies $v(Z-b)\ge v(a-b)$. Hence $V\ge v(Z-a)+v(a!)\ge 2j_0+\delta-1$. This proves both directions without assuming that $g$ increases. $\square$

## Density and a finite error bound

For fixed $\delta$, keep $a=0,1,\ldots$ in order unless $a\equiv b\pmod{M_b}$ for an already kept $b<a$. Call the retained set $R_\delta$. Then

$$
\lambda_\delta=1-\sum_{a\in R_\delta} M_a^{-1},\qquad
\left|\#\{1\le A\le N:\gamma(A)=\delta\}-N\lambda_\delta\right|
\le (2p-1)\lceil\log_p(wN+1)\rceil+3
$$

for $N\ge1$. In particular $\lambda_0+\lambda_1=1$.

To see this, use the progressions $C_a=\{Z>a:Z\equiv a\bmod M_a\}$. If $b<a$ and they intersect, the smaller modulus divides $a-b$. Since $M_a>a$, necessarily $M_b<M_a$ and $C_a\subset C_b$. Conversely the discard rule implies this containment. Thus the retained progressions are disjoint and cover precisely the exclusions. The exponents $G_\delta(a)$ need not be monotone.

For each $a$, multiplication by $w$ permutes the residues modulo $M_a$. Among $1\le r\le N$ the count in $C_a$ differs from $N/M_a$ by at most two, allowing for $wr=a$. In fact the first hit is at $r=(a+(w-(a\bmod w))M_a)/w$ since $M_a\equiv1\bmod w$.

For any integer $L\ge0$ the sum of all reciprocal moduli with $a\ge wL$ is at most $w\sum_{j\ge L}p^{-1-\delta-j}=p^{-L-\delta}$. Take $L=\lceil\log_p(wN+1)\rceil$. This tail has no hits and contributes at most one to the expected count. For $1\le r\le N$, $e(r)\le L$ by the digit bound. Requiring $A\le N$ removes at most $L+\delta$ candidates. Include $r=0$ only for $\delta=1$. Each exponent is counted once by minimality, giving the stated bound.

## Checks

Run `python paper/lens-gamma-check-v60.py` from the repository root. The [script](lens-gamma-check-v60.py) scans factorial valuations for first hits and independently enumerates the forbidden progressions by digit sums. Overlaps are marked once. The density column uses the disjoint series above, rounded to ten decimal places.

| Prime | $\gamma=0$ through 100,000 | $\gamma=1$ through 100,000 | $\lambda_0$ |
|---:|---:|---:|---:|
| 2 | 35,495 | 64,505 | 0.3549412151 |
| 3 | 28,301 | 71,699 | 0.2830126972 |
| 5 | 19,001 | 80,999 | 0.1900148529 |
| 7 | 13,947 | 86,053 | 0.1394558101 |
| 11 | 9,010 | 90,990 | 0.0900826446 |

From `lean/` run `lake build GrossCrossings.Directional.LensAudit56`. The [audit](../lean/GrossCrossings/Directional/LensAudit56.lean) checks the 11 proof modules, including `nested`, `rejected_iff` and `selected_iff`. The proof of the limiting frequency uses the additional counting argument above.
