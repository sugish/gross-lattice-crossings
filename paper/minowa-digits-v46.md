# A digit formula for the entire coefficient obstruction

> Historical derivation. See the [Lean audit and scope](lens-results-v51.md), [direct comparison](lens-vandermonde-v51.md) and [limit law](lens-clt-v51.md) for later results.

**Research working note v46.** Companion to [the setup and first examples](minowa-ideas-v45.md). The argument below is on paper. The arithmetic has separate computational checks. The passage from topology to the finite presentation uses Minowa's preprint and has not been formalized here. The formula optimizes one obstruction. Actual topological complexity may be larger than the resulting lower bound.

## Statement

Fix an odd prime $p$, put $w=p-1$, $P=pw$, $W=p^2-1$. Set $Q=p^A$, $m=Q-1$, $L'=\lfloor\log_p(1+WA)\rfloor$ and assume
$$ A\ge 2L'+1,\qquad WA\le Q-2.$$
Both hold for all sufficiently large integers $A$ at fixed $p$. Write $s_p$ for the sum of the base-$p$ digits, and define
$$
 e(k)=\frac{s_p(wk)}{w},\qquad
 K=\min\{k\ge0:k+e(k)+1\ge A\},\qquad
 \gamma=A-K-e(K).
$$

**Proposed arithmetic theorem.** We have $\gamma\in\{0,1\}$. At the fixed source index $m$ the first detection parameter in [Minowa, Lemma 5.1](https://arxiv.org/pdf/2612.15373#page=12) is exactly
$$\boxed{d_* = WK + w\gamma}.$$
The same threshold holds if one uses all the relations of [Theorem 4.5](https://arxiv.org/pdf/2612.15373#page=9) for the single power used in that proof, including the final generators. This says nothing about other classes, operations or cohomology theories. In particular, failure to detect does not imply existence of an axial map.

Under the external inputs in the companion note, $T_p(Q-1)\ge 4Q-4-2d_*$ and $\Delta_p(Q)\le 2d_*+5$. An independent check of the extra unit in the comparison with axial maps is still desirable. A numerical check at a smaller $A$ does not enlarge the stated range of the theorem.

## 1. The complete presentation

Take $0\le d\le WA$, $n=2m-d-1$, $J=d+1-\lfloor(d+1)/(p+1)\rfloor$. For an index $i$ put $q_i=\lfloor i/w\rfloor$, $\chi(i)=q_i-\lfloor q_i/p\rfloor$, $t_i=q_i-1-\lfloor(q_i-1)/p\rfloor$. In particular $t_i=0$ if $q_i=0$.

Represent the free generators $\gamma_j$ in Theorem 4.5 by $z^j$ over $\mathbb Z_{(p)}$, truncated modulo $z^{d+1}$. Set
$$
 U_j=z^j(1-z^w)^{-\chi(j)},\quad
 u_j=\lfloor j/P\rfloor,\quad a_j=\lfloor(d-j)/w\rfloor .
$$
For $j<J$ the defining relation is $p^{1+u_j}U_j$. For $j\ge J$ it is $p^{1+a_j}z^j$. On this last segment the latter generators can be replaced by $p^{1+a_j}U_j$. All terms added have larger indices and their exponents $a_{j'}$ are no larger than $a_j$. The change of generators is therefore integral unitriangular. Since $j<J$ is equivalent to $\lfloor j/p\rfloor\le d-j$, the whole relation module in this basis is diagonal with entries $p^{1+\min(u_j,a_j)}$.

The dual functional at $i$ is
$$\phi_i(F)=[z^i]\,(1-z^w)^{t_i}F.$$
Indeed if $j=i-kw$ for $k>0$, then $0\le t_i-\chi(j)\le k-1$ by the floor formulas, so its contribution vanishes. The cases $i=j$, $j>i$ and incongruent indices are immediate.

In the notation of Minowa's duality construction, use $M$ for the auxiliary integer, $b=M-n-2$, and $F=z^{d-b}(1+z)^{m+b-d}$. The coefficients of $F$ at negative powers cannot contribute since $wt_i\le i$. Reversing coefficients and changing the sign of $z$ gives, up to sign,
$$
 \phi_i(F)=\pm[z^{m+wt_i-i}]\,(1-z)^{M-m-1}(1-z^w)^{t_i}.
$$
Choose $M$ a sufficiently large power of $p$ satisfying the hypotheses in [Minowa, §3](https://arxiv.org/pdf/2612.15373#page=6), with $b\ge m$ and $v_p(M)\ge 1+\lfloor d/P\rfloor+\lfloor\log_p m\rfloor$. For $1\le j\le m$ the identity $\binom Mj=(M/j)\binom{M-1}{j-1}$ shows that $(1-z)^M$ may be replaced by $1$ in these coefficients modulo $p^{1+\lfloor d/P\rfloor}$. Thus, writing
$$
 C_i=[z^{m+wt_i-i}]\,(1-z)^{-Q}(1-z^w)^{t_i},\qquad v_i=v_p(C_i),
$$
nonvanishing in this presentation is equivalent to existence of an $i$ with $v_i\le \min(u_i,a_i)$. Equivalently $i\ge P v_i$ and $d\ge i+w v_i$. This is an arithmetic statement in the given presentation. Its topological use requires the identification of the class and the duality step of the preprint.

## 2. Block maxima are digit sums

By Section 3 of the [companion argument](minowa-ideas-v45.md), now using $L'$ so the calculation applies through $WA$,
$$v_i=A-E(i),\qquad E(i)=\sum_{j=0}^{t_i}v_p(i+1-wj)-v_p(t_i!).$$
Write $i=Pk+wr+u-1$ with $0\le r\le w$, $1\le u\le w$, and $T=wk$.

If $r=0$, $t_i=T$ and the numerator consists of the terms $wj+u$ for $k\le j\le pk$. Among the terms for $0\le j\le pk$ the multiples of $p$ have indices $j=u+p\ell$ with $0\le\ell<k$. Dividing each by $p$ gives $w\ell+u$, exactly the initial segment to be removed. Hence the numerator valuation is $k$ and
$$E(i)=k-v_p(T!)=e(k)$$
by the factorial digit formula.

If $r>0$ then $t_i=T+r-1$. The product loses the term $T+u$ and gains the $r$ terms with indices $pk+1,\ldots,pk+r$. Only the term at $pk+u$ can be a multiple of $p$, and it equals $p(T+u)$. With $\epsilon=[r\ge u]$ this gives
$$E(i)=k+\epsilon-(1-\epsilon)v_p(T+u)-v_p((T+r-1)!)\le e(k)+\epsilon.$$
In particular $E(Pk+w)=e(k)+1$, and offsets below $w$ have value $e(k)$.

## 3. Exact first detection

The condition $i\ge P v_i$ is $k+E(i)\ge A$. Thus the first possible block is $K$. We have $K>0$ under the stated size assumptions. Since $e(k+1)\le e(k)+1$ by the factorial formula and the preceding block failed, $\gamma$ is $0$ or $1$. The first successful index is $i_*=PK+w\gamma$, yielding $d(i_*)=WK+w\gamma$. All required indices exist since $K\le A-1$.

Even allowing the final relations, every admissible $i$ in block $k$ has
$$i+w v_i\ge Pk+w(A-e(k))$$
because $i-Pk\ge w\epsilon$ when $r>0$. The right side increases by at least $P-w=w^2$ from block to block. Equality holds at $i_*$. This proves the asserted coincidence. No monotonicity of $k+e(k)$ was assumed.

## 4. A typical exponent and an exceptional exponent

For fixed $p$ let $X(A)=A-d_*(A)/W=e(K)+p\gamma/(p+1)$. The companion argument gives the full cluster set $[0,1]$ for $X(A)/\log_p A$. There is also a prediction with a short probabilistic proof for a uniformly sampled exponent. Extend $X$ arbitrarily at the finitely many excluded exponents. For $A$ uniform on $\{1,\ldots,p^h\}$,
$$
 \frac{X(A)-h/2}{\sqrt{h(p+1)/(12(p-1))}}
 \ \Longrightarrow\ \mathcal N(0,1).
$$
Indeed $wA\bmod p^h$ is uniform, so its $h$ base-$p$ digits are independent uniform digits. The higher part of $wA$ has bounded digit sum. Divide the classical independent-sum central limit theorem by the digit scale $w$. It remains to justify replacing $A$ by the selected $K$. Outside the finite exceptions $0\le A-K\le h+2$ since $K\le A$ and $e(K)$ is bounded by the number of digits in $wK$. Put $b=\lceil 2\log_p(h+2)\rceil$. The probability that $wA\bmod p^b<w(h+2)$ is $O_p(1/h)$ for large $h$. Otherwise subtracting $w(A-K)$ changes only the lowest $b$ digits. Hence $|e(A)-e(K)|\le b=o(\sqrt h)$ outside a set of vanishing probability. The remaining term involving $\gamma$ is bounded. This proves the distributional statement for the arithmetic threshold. There is no corresponding conclusion about the distribution of TC.

## 5. Independent checks

Run [minowa-digits-v46.py](minowa-digits-v46.py) with Python 3.10 or later, using default assertion checking. The script checks 334,000 block values against modular residue counts and compares 621 minima with both optimizations. It also eliminates the original triangular relations at $d_*-1$ and $d_*$ for eight examples, using the limiting binomial residues. In these eight checks it does not use the digit formula to decide nonvanishing. Some small examples are outside the sufficient size condition. The computation does not certify the input topology.

## 6. The mathematical decision

Further optimization inside this one power of the given presentation cannot close the remaining factor $p+1$ between the leading bounds for the jump. A useful next test would treat $Q=125$, where this obstruction gives $T_5(124)\ge440$. Attempt either a stronger obstruction at the next index or a geometric construction near this threshold. For the asymptotic problem one needs a construction on a growing sequence, or a stronger detector with a different leading constant. The [simultaneous relative-class comparison in Lean](https://github.com/sugish/gross-lattice-crossings/blob/c58a16a53a527413ecdd21ef87a80894b8194687/lean/GrossCrossings/Directional/LensCriterion45.lean) remains a separate, concrete milestone towards a first completely formal unboundedness proof.
