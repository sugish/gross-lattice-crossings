# The step just before a prime power

> Historical setup. The arithmetic is now [checked in Lean](lens-results-v51.md). For the geometric construction see [the unboundedness proof](lens-unbounded-v50.md).

**Research working note v45.** This is a proposed arithmetic argument, with computational checks. It has not been formalized in Lean. The topological consequences use a cited preprint. They require a separate review of its topological and cohomological inputs. No priority claim is intended.

## 1. What to measure

Fix an odd prime $p$. Write $T_p(m)$ for reduced topological complexity of $S^{2m+1}/C_p$ with its scalar action, and $\Delta_p(m)=T_p(m)-T_p(m-1)$. At $Q=p^A$, $T_p(Q)=4Q+1$ by [Farber and Grant, Theorem 13](https://arxiv.org/pdf/0706.2497#page=8) after converting to reduced TC. Thus any improvement of the lower bound for $T_p(Q-1)$ improves an upper bound on the jump at $Q$.

The principal question is to determine the lower and upper limits of $\Delta_p(p^A)/A$. In particular, are they equal? The [current geometric argument](https://github.com/sugish/gross-lattice-crossings/blob/c58a16a53a527413ecdd21ef87a80894b8194687/paper/lens-log-v31.md) on paper gives a lower bound $2(p-1)A-O_p(\log A)$. That argument and the new upper estimate below are both outside the completed Lean results.

### Two distinct external inputs

1. [Minowa, Lemma 5.1](https://arxiv.org/pdf/2612.15373#page=12) in the December 2026 preprint supplies a sufficient obstruction to an axial map. We specialize it to $m=Q-1$.
2. If the least axial index is $b$, the published comparison [González, Velasco and Wilson, Definition 1.1 and equation (1.2)](https://math.jhu.edu/~wsw/papers2/math/51-3-author-gift-G2VW-2013.pdf#page=3) gives $T_p(m)\ge 2b$. The equivalence with biequivariant sphere maps is also [Minowa, Proposition 2.8](https://arxiv.org/pdf/2612.15373#page=5). [Minowa, Theorem 2.5](https://arxiv.org/pdf/2612.15373#page=4) states $2b+1$. We keep the extra unit separate until its independent justification has been checked.

Set $w=p-1$, $P=pw$, $W=p^2-1$. For $0\le d\le m-1$, $m\ge p-1$, take $n=2m-d-1$. The eligible indices are
$$0\le i< d+1-\lfloor(d+1)/(p+1)\rfloor.$$
For a given $i$, the least eligible $d$ is $d(i)=i+\lfloor i/p\rfloor$, by writing $i=pu+r$ with $0\le r<p$. Set
$$q=\lfloor i/w\rfloor,\qquad t=q-1-\lfloor(q-1)/p\rfloor.$$
The formula gives $t=0$ at $q=0$, using the mathematical floor. On substituting the polynomial $\sigma$ from the lemma its test becomes
$$
 C_i=[z^{Q-1+wt-i}]\,(1-z)^{-Q}(1-z^w)^t,\qquad
 v_p(C_i)\le\lfloor i/P\rfloor. \tag{1}
$$
We set $v_p(0)=+\infty$. A successful test rules out index $n$, hence all smaller indices by inclusion. Thus with $N=n+1=2m-d$ we have
$$T_p(m)\ge2N,\qquad \Delta_p(Q)\le 2d+5.$$
Using the stronger comparison instead would give $2N+1$ and $2d+4$. We optimize (1) at this fixed source dimension. An unsuccessful test gives no existence statement about axial maps.

## 2. An infinite family beating the optimized bound in Theorem 1.1

Take $h\ge2$, $H=p^{h-1}$, $s=(H-1)/w$, $A=s+h$, $Q=p^A$. The exact first successful index in (1) is
$$i=pH-1,\qquad d=(p+1)H-2,\qquad N=2Q-(p+1)H.$$
Indeed $Q\ge p^2H$ gives the size restrictions. Here $q=ps+1$, $t=H-1$ and the valuation threshold is $s$. Put
$$B_R=\binom{2Q-R-1}{Q-R}
=\frac Q{Q-R}\prod_{k=1}^{Q-R-1}\left(1+\frac Qk\right),\qquad 1\le R<Q.$$
Every factor of the product is a $p$-adic unit. Hence $v_p(B_R)=A-v_p(R)$. The expansion of $C_i$ uses the indices
$$R_j=i+1-wt+wj=H+p-1+wj,\qquad 0\le j\le H-1.$$
Only the last is $p^h$. Its coefficient is a sign and its valuation is $s$. Every other term has valuation at least $s+1$. For smaller indices every $R_j$ lies between $1$ and $i'+1<p^h$ and the threshold is at most $s$. This proves first success.

**Strict improvement.** Write $D_p(m)$ for the maximum in [Minowa, Theorem 1.1 and the following definition](https://arxiv.org/pdf/2612.15373#page=2). For $H>3$,
$$D_p(Q-1)<4Q-2(p+1)H=2N.$$
In particular this comparison does not depend on the extra unit.

For an admissible $k$, put $x=Q-k$, $r=v_p\binom{2k}k$, and use $\alpha,\beta$ as in that theorem. Then $\alpha\ge wr$ and $0\le\beta\le 2p-4$. Indeed both parameters vanish for $r=0$. Otherwise write the paper's $u+1=w(p-2)v+wj+r_0$ with $0\le j<p-2$ and $0\le r_0<w$. Its correction $\delta_u$ equals $1$ exactly at $j=r_0=0$. Substitution gives $\beta=2(p-2)+1-j-r_0-(p-2)\delta_u$, between $2$ and $2p-4$. The subtracted unit in $\alpha$ can occur only with $v\ge1$.

Write its candidate bound as $4Q+1-2F$ where
$$F=2x+w\alpha-\beta+\lfloor\beta/p\rfloor.$$
We have $F\ge2x$ since $w\alpha\ge\beta$, and $F\ge x+p\alpha+1$ since $x\ge\alpha+\beta+1$. Suppose $F\le(p+1)H$. Then $x<pH$. Doubling $k=Q-x$ gives a carry at every modulus $p^{h+1},\ldots,p^A$ since $2x<p^{h+1}$. By Kummer's theorem $r\ge s$, so $\alpha\ge H-1$. Consequently $x\le H+p-1<pH/2$ for the stated $H>3$. The extra carry at modulus $p^h$ forces $\alpha\ge H+p-2$. Hence $F\ge(p+1)\alpha+2>(p+1)H$, a contradiction. Integrality gives the strict comparison.

| $p$ | $h$ | $m$ | $D_p(m)$ | $i$ | $d$ | $2N$ | $2N+1$ with stronger comparison |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 2 | 26 | 85 | 8 | 10 | 84 | 85 |
| 5 | 2 | 124 | 427 | 24 | 28 | 440 | 441 |
| 7 | 2 | 342 | 1219 | 48 | 54 | 1260 | 1261 |
| 3 | 3 | 2186 | 8665 | 26 | 34 | 8676 | 8677 |

The first row explains the exclusion $H=3$. These are bounds. The exact values of $T_p(m)$ have not been determined here.

## 3. Exact valuation at every sufficiently large exponent

Let $A$ now be any positive integer, $L=\lfloor\log_p(1+PA)\rfloor$. Assume
$$A\ge 2L+1,\qquad WA\le Q-2.$$
These conditions hold eventually for each fixed $p$. For $0\le i\le PA$ define
$$E(i)=\sum_{j=0}^t v_p(i+1-wj)-v_p(t!).$$
Then
$$
 0\le E(i)\le L,\quad v_p(C_i)=A-E(i),\quad
 \text{success}\ \Longleftrightarrow\ \lfloor i/P\rfloor+E(i)\ge A. \tag{2}
$$

For each modulus $p^\nu$, the number of multiples among $i+1-wj$ for $0\le j\le t$ exceeds $\lfloor t/p^\nu\rfloor$ by zero or one. The excess is one if and only if the least nonnegative residue of $(i+1)w^{-1}\bmod p^\nu$ is at most $t\bmod p^\nu$. No modulus larger than $i+1$ contributes. This gives the first bounds.

To see why cancellation is controlled, set $U=\prod_{k=1}^{Q-1}(1+Q/k)$, a $p$-adic unit. For $1\le R\le 1+PA$,
$$
 B_R=\frac{-QU}{R}(1-Q/R)^{-1}
 \prod_{j=1}^R(1+Q/(Q-j))^{-1}
 \equiv\frac{-QU}{R}\pmod {p^{A+1}}.
$$
Indeed each correction is $1$ modulo $p^{A-L}$ and the leading factor has valuation at least $A-L$. The absolute error has valuation at least $2(A-L)\ge A+1$. With $R_0=i+1-wt\ge1$ we have the rational partial fraction identity
$$
 \sum_{j=0}^t\frac{(-1)^j\binom tj}{R_0+wj}
 =\frac{w^t t!}{\prod_{j=0}^t(R_0+wj)} .
$$
This follows by matching the residues as a function of $R_0$ and using decay at infinity. After multiplication by $-QU$ the right side has valuation $A-E(i)\le A$, so the absolute errors cannot affect it. This proves (2).

Let $d_*(A)$ be the least $d$ for which (1) succeeds at $m=Q-1$. The index $i=PA$ succeeds and none below $P(A-L)$ can succeed. Thus
$$W(A-L)\le d_*(A)\le WA,\qquad \Delta_p(Q)\le 2WA+5.$$
In this particular coefficient test the leading constant $W$ of the threshold cannot be improved by another choice of $i$. It remains open how close this is to the true topological bound.

## 4. A full interval of fluctuations of the test

Define
$$X(A)=A-\frac{d_*(A)}{W}.$$
The set of subsequential limits of $X(A)/\log_p A$ is $[0,1]$. This is about the optimized **test threshold only**. The jump itself is bounded on only one side by the test.

Indeed $0\le X(A)\le L$. Fix $0<\theta<1$ and take $\ell=\lfloor\theta v\rfloor$ as $v$ tends to infinity. Put
$$S=(p^{\ell-1}-1)/w,\qquad A'=S+\ell+1,\qquad A=p^v+A'.$$
Eventually $L=v+1$ and $A'>L$. Every possible first successful index can therefore be written $i=Pp^v+i'$ with $0\le i'\le PA'$. Since $t(i)=wp^v+t(i')$, the extra-multiple counts in (2) coincide at all levels $\nu\le v$. In fact $i+1$ and $t(i)$ reduce to $i'+1$ and $t(i')$ at those levels. The only possible new level is $\nu=v+1$.

Take $i'=p^\ell-1=PS+w$. It contributes all $\ell$ levels through $\ell$ since $j=0$ works. For the extra level choose
$$j=\frac{p^\ell+(p-2)p^{v+1}}{p-1}.$$
It is an integer, $j\le wp^v$ by $\ell\le v$ and $1+p(p-2)=w^2$, and $wj\equiv i+1\pmod{p^{v+1}}$. Moreover $wp^v\le t(i)=wp^v+p^{\ell-1}-1<p^{v+1}$. Thus $E(i)=\ell+1$, and $\lfloor i/P\rfloor=p^v+S$, so this index succeeds. For smaller $i'\ge0$ we have $E(i')\le\ell-1$, so even the additional level gives at most $\ell$ while the floor cannot increase. Smaller indices outside the translated range have already been ruled out by (2). Consequently
$$d_*(A)=W(p^v+S)+w,\qquad X(A)=\ell+1-\frac{1}{p+1}.$$
As $\log_p A=v+o(1)$, this realizes $\theta$. The endpoints follow by closedness of the set of finite cluster points.

## 5. Checks and research priorities

Run the adjacent [standard-library Python check](minowa-ideas-v45.py) with Python 3.10 or later. It reproduces the twenty $D_p$ entries in Table 1, the four rows in Section 2, 525 direct coefficient valuations across five pairs $(p,A)$, and 48 shifted thresholds via (2). The 48 large cases use the valuation formula. Only the smaller tests expand the coefficients.

1. **Certify the obstruction.** Check the dependency chain into Minowa's Lemma 5.1 and the comparison with axial maps, keeping the extra unit separate. Formalize the finite valuation identities and the strict comparison with $D_p$ first.
2. **Build a matching construction.** In the [current Lean criterion](https://github.com/sugish/gross-lattice-crossings/blob/c58a16a53a527413ecdd21ef87a80894b8194687/lean/GrossCrossings/Directional/LensCriterion45.lean), the missing input is a simultaneous choice of the pole and both pure representatives with the required relative class on a common skeleton, at every stride. The Lean implication from this input to unboundedness does not yet give a rate.
3. **Test sharpness of the invariant.** To link the arithmetic fluctuation to actual TC, first try either a better obstruction or a construction that meets the coefficient threshold on the sparse family in Section 2. Proving the entire interval for the test would not by itself imply any such interval for TC.
