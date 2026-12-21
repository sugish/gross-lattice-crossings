# A conductor imbalance forces many surviving residues

This study concerns the four prime counts in the
[Gross lower-tail model](../paper/directional/spectrum/tail-oscillation.md).
It gives a way to prove noncancellation using dyadic zero counts. No assumption
of simple zeros, disjoint zero sets, or linear independence of ordinates occurs.
The older route using a Landau formula at 17 is unnecessary for this proof.
The file [FinalAudit.lean](FinalAudit.lean) lists the precise Lean statements and checks
their axiom dependencies. A theorem with an explicit hypothesis still requires it.

## What to check first

| Claim | Lean entry | Extra mathematical input |
|---|---|---|
| Many distinct heights survive cancellation, and $\Theta=1/2$ | [VerifiedZeros](VerifiedZeros.lean), §1 below | None |
| $0<\sum_t \lvert b_t\rvert^2<\infty$ and two signs for the moving zero sum | [GrossConclusion](GrossConclusion.lean), [Variance](Variance.lean) | None |
| Weighted to ordinary strict counts at the fluctuation scale | [PrimeTransfer](PrimeTransfer.lean) | None |
| Error $O(\sqrt y\log y)$ for each ordinary prime count relative to $\operatorname{Li}(y)/8$ | [PrimeWindows.strict_counts](PrimeWindows.lean) | None |
| Both signs in every sufficiently long log interval for the prime-count model | [PrimeWindows.both](PrimeWindows.lean) | None |
| Identification for intrinsic counts and nonconjugate trace-basis orders | [LawClosed](LawClosed.lean), [LawResults](LawResults.lean) | None |
| One family ramified at $p$ and infinity, with all maximal orders, for the entire law | [LawRamified](LawRamified.lean), [comparison](ramified.md) | None |
| All maximal orders in a prescribed family of algebras | [LawResults](LawResults.lean) | Eventual `RationalClass` |
| Oscillation of the logarithm of the limiting lattice probability | [LawActual](LawActual.lean) | None |

Here “none” includes the use of already proved Lean theorems, notably the
[compact zero theorem](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Statements.lean)
and a port of the Riemann–von Mangoldt and local estimates from
[Zeta23](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/zeta23).
No claim of priority or external review is made.

## 1. Many surviving residues

For the eight Dirichlet characters $\chi$ modulo 24 let $q_\chi$ be the
conductor and $m_\chi(t)$ the analytic order at $\rho_t=1/2+it$,
zero at regular nonzeros. The characters are real. Put
$m_a(t)=\sum_\chi\chi(a)m_\chi(t)$ for $a=13,17,19,23$ in that order,
and let the respective scales $d_a$ be $3,1,5,25$. Define

$$
b_t=-\frac{1}{8\rho_t}\sum_a d_a^{\rho_t} m_a(t).
$$

[Multiplicity24](Multiplicity24.lean) identifies this number with the
four-scale residue in the previous bridge. We first combine coincident
zeros at each height, including all their multiplicities. Denote by $S_T$ the
union of distinct ordinates in $(T,2T]$. Then some $k>0$ satisfies

$$
\#\{t\in S_T:b_t\ne0\}\ \ge k\, T/\log T
\qquad\text{for all sufficiently large real }T.
$$

**Proof.** The key is to count the row $a=13$ before the four-scale
projection. The two-term dyadic count for the primitive inducer is

$$
N_\chi(T,2T)=\frac T{2\pi}
\left(\log\frac{T}{2\pi}+2\log 2-1+\log q_\chi\right)+O_\chi(\log T).
$$

See [the character theorem](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/zeta23/Zeta23/ThmE/MainTermChi.lean),
[the zeta case](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/zeta23/Zeta23/RvM/MainTerm.lean), and [the common-height identity](Height24.lean).
The conductor-one case uses zeta. Removing imprimitive Euler factors
preserves the orders in the open strip by [PrimitiveOrder](PrimitiveOrder.lean).
The compact zero theorem places every open-strip zero on the critical line.
Thus the count equals $\sum_{t\in S_T}m_\chi(t)$ exactly.

The common part cancels because $\sum_\chi\chi(13)=0$.
The sign $+1$ is equivalent to factoring through modulus 12. The four
positive characters include the principal one, whereas each negative
character has conductor at least 8. Consequently

$$
\sum_\chi\chi(13)\log q_\chi\ \le 3\log 12-4\log 8 <0.
$$

The strict inequality suffices. See [Conductor24](Conductor24.lean) and
[RvmSlope](RvmSlope.lean). In particular $\left|\sum_{t\in S_T}m_{13}(t)\right|
\ge cT$ for some $c>0$. The unit-window counts with multiplicities give
$\lvert m_a(t)\rvert\le K\log T$ simultaneously for all four rows.
[BinFromLocal](BinFromLocal.lean) handles the endpoint convention by
covering a floor bin $[n,n+1)$ with two disjoint right-closed windows.

Now fix the four signed integers with $m_{13}\ne0$.
Set $z=5^{it}$, $w=3^{it}$ and
$(A,B,C,D)=(m_{17},\sqrt5m_{19},5m_{23},\sqrt3m_{13})$.
If $b_t=0$ then $A+Bz+Cz^2=-Dw$. Taking absolute squares gives

$$
(A+Bz+Cz^2)(C+Bz+Az^2)-D^2z^2=0.
$$

This polynomial is nonzero. If all coefficients vanished, $AC=0$ and
$B(A+C)=0$, forcing one of $A^2,B^2,C^2$ to be $D^2$.
Each alternative contradicts the parity of the exponent of 3 in an
integer square since $m_{13}\ne0$. Thus at most four values of $z$ work.
Each determines $w$, and $(z,w)$ determines the real height uniquely
by multiplicative independence of 3 and 5. See
[FourRoots](FourRoots.lean), [Phase35](Phase35.lean), and
[ResidueCount](ResidueCount.lean).

There are $O(\log^4 T)$ such integer tuples. The cancelled heights with
$m_{13}\ne0$ therefore cost at most $O(\log^5 T)=o(T)$ in the signed
sum. Heights with $m_{13}=0$ contribute zero to that sum regardless
of their cancellation. Each surviving height contributes at most $K\log T$
in absolute value. This proves the stated bound. It does not give a
positive proportion of all zeros or a uniform lower bound for $\lvert b_t\rvert$.

Let $\kappa$ be the level-24 character attached to discriminant $-24$.
All four classes have $\kappa(a)=-1$. Matching the multiplicities of
$\chi$ and $\chi\kappa$ for every $\chi$ would make all four rows zero.
Thus nonzero residues give arbitrarily high points of the mismatch set
$\mathcal D$, and $\Theta=\sup\{\Re\rho:\rho\in\mathcal D\}=1/2$.
See [Survival](Survival.lean) and [VerifiedZeros](VerifiedZeros.lean).

## 2. The strict prime-count observable

Write $\pi_a(y)=\#\{\ell<y:\ell\text{ prime},\ \ell\equiv a\bmod24\}$,
$\operatorname{Li}(y)=\int_2^y dt/\log t$ and
$M(x)=\pi_{17}(25x/7)-\pi_{17}(x)$. The formula used here is

$$
F(x)=2^{-9-\sum_a\pi_a(d_ax)}(1+2^{-M(x)}),\quad
E(x)=-\log_2F(x)-9-\tfrac18\sum_a\operatorname{Li}(d_ax),\quad
Y(u)=u e^{-u/2}E(e^u).
$$

For the strict weighted sum put
$D_a(y)=\sum_{n<y,\ n\equiv a\bmod24}\Lambda(n)-y/8$.
None of the four classes contains a square. [PrimePowers](PrimePowers.lean)
bounds the remaining higher powers on the cube-root scale, and
[AbelPrime](AbelPrime.lean) and [PrimeTransfer](PrimeTransfer.lean) give

$$
\pi_a(y)-\tfrac18\operatorname{Li}(y)=
\frac{D_a(y)}{\log y}+\int_2^y\frac{D_a(v)}{v\log^2 v}\,dv
+\frac1{4\log 2}+o(\sqrt y/\log y).
$$

The constant comes from the lower endpoint. The bounded adjustment from
$M$ disappears on the normalized scale. Neither step needs a hypothesis on
the size of $D_a$. The separate big-O implication uses an upper bound on it.

## 3. Closing the formula at the required heights

The proof only needs $x=d e^u$, $T=e^u$, with $d$ a fixed positive integer.
For every character $\chi$ modulo 24 it suffices to show

$$
e^{-u/2}\left(\sum_{n<x}\chi(n)\Lambda(n)-{\bf1}_{\chi=1}x+
\sum_{\substack{0<\Re\rho<1\\L(\rho,\chi)=0\\|\Im\rho|\le T}}
n_\chi(\rho)\frac{x^\rho}{\rho}\right)\ \longrightarrow\ 0 .
$$

Here $n_\chi(\rho)$ denotes the analytic order of $L(s,\chi)$ at the
complex point $\rho$, so $n_\chi(\rho_t)=m_\chi(t)$.
The variable $u$ tends to positive infinity through all real values. See
[PITerms](PITerms.lean) and [the scaled statement](PISum.lean).
The formula on the [primitive character](https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab/src/Formalism/PeriodIntegrals/ExplicitFormula.lean) supplied by
[PIClosed](https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab/src/Formalism/PeriodIntegrals/ExplicitFormulaCounts/ExplicitFormula.lean) has **inclusive** integer cutoff $n\le x$ and
**strict** zero cutoff $|\Im\rho|<T$. Its range $2\le T\le x$ covers $d=1$
including $T=x$. For fixed conductor $N$ the error is bounded by a constant
times $d\log^2(Nd e^{2u})+\log(Nd e^u)+K_\chi$, with $K_\chi$ the fixed
contribution for $|\Im\rho|<1$. [PIError](PIError.lean) proves that this
bound tends to zero after multiplication by $e^{-u/2}$.

Three checks convert this primitive statement to the displayed limit.

1. [PIImprimitive](PIImprimitive.lean) compares the main terms, which
   agree because the primitive inducer is principal exactly when the
   original character is principal. On the support of $\Lambda$, changing
   the character can affect only powers of 2 and 3. Including the strict
   integer endpoint correction, the cost is at most $6\log x$ for $x\ge2$.
2. [PIAlign](PIAlign.lean) identifies the open-strip zeros **with orders**.
   The Euler factors removed in inducing a character do not vanish in
   this strip. This also treats the conductor-one case.
3. [PIHeight](PIHeight.lean) bounds the difference between strict and
   inclusive height cutoffs. On the critical line there are at most two
   distinct boundary points. The local order bound controls their full
   multiplicities. The cost is at most $4Cd\log T$ for $T\ge3$ with the
   local order constant $C$. No avoidance of zero heights is required.

[PIBridge](PIBridge.lean) adds the errors before taking the limit.
[PISum](PISum.lean) averages over the eight characters and uses one common
height in all four rows. [PrimeWindows](PrimeWindows.lean) supplies the
primitive formula and states the final conclusions.

### An alternative, stronger input

The original route through `ExplicitInput.PublishedBound` in
[Endpoint24](Endpoint24.lean) uses an all-$x,T$ estimate. It remains
available separately. The proof above never assumes that estimate.

[ExplicitInput.PublishedBound](Endpoint24.lean) is a fixed-modulus consequence
on paper of [Bhowmik, Halupczok, Matsumoto and Suzuki, Lemma 4, p. 7](https://arxiv.org/pdf/1704.06103#page=7).
For each $\chi\bmod24$ it asks for $C_\chi\ge0$ such that for all real $x,T\ge2$,

$$
\left|\sum_{n\le x}\chi(n)\Lambda(n)-{\bf1}_{\chi=1}x+
\sum_{\substack{0<\Re\rho<1\\ L(\rho,\chi)=0\\|\Im\rho|\le T}}
n_\chi(\rho)\frac{x^\rho}{\rho}\right|
\le C_\chi\left(1+\log x+\frac{x}{T}\log^2(24xT)\right).
$$

Here the sum indexes distinct points and the analytic order supplies the
multiplicity. The fixed constant in the published formula and $\log(48)$
are absorbed in $C_\chi$. The formula covers imprimitive characters.
[AlignZeros](AlignZeros.lean) checks the precise zero set and orders.
Changing to the strict cutoff costs at most $\log x$ by [Endpoint24](Endpoint24.lean).
The published estimate is an argument to the alternative route in
[GrossConclusion](GrossConclusion.lean). No new axiom is declared.

## 4. What oscillates

Write $R(u)=\sum_{0<|t|\le e^u} b_t e^{itu}$ over the common set of zero
heights. This finite sum is real by [OrderSymmetry](OrderSymmetry.lean) and
[SignalReal](SignalReal.lean). There is no central term. [Central24](Central24.lean)
uses positivity of the factored periodic kernel for each nonprincipal
character and the real zeta sign for the principal character.

Set $V=\sum_{t\in\mathbb R}|b_t|^2$ including both signs of the heights.
The local counts give a bin mass $O(\log(2+|n|)/(1+|n|))$, which gives
summability, and §1 gives $V>0$. For any positive $\gamma$ with $h=|b_\gamma|>0$,
choose $0<c<h/2$ and $0<\delta<(h/2-c)^2/V$. For every sufficiently large
$L$ and **every** $U\ge\log 21$, the subsets of $[U,U+L]$ where
$R(u)>c$ and $R(u)<-c$ each have Lebesgue measure greater than $\delta L$.
This is the zero-side theorem.

The same bounds hold for $Y$ by [PrimeWindows.quantitative](PrimeWindows.lean).
[PrimeWindows.witness](PrimeWindows.lean) takes $c=h/4$ and $\delta=h^2/(32V)$
simultaneously. [PrimeWindows.both](PrimeWindows.lean) gives the existence
statement. The variable $u$ is the logarithm of the real cutoff $x$.
These lower bounds on proportions do not assert the existence of a sign
density or give a frequency over primes indexing lattices.

The proof uses $x=d_a e^u$ with one common height $T=e^u$.
Orthogonality, the moving cutoff, and normalization are verified by
[FromExplicit](FromExplicit.lean). [BinTail](BinTail.lean) and
[MovingSeries](MovingSeries.lean) give approximation in mean square
uniformly in the start of the window. [RowLimit](RowLimit.lean) deduces
decay of the normalized Abel integral from that mean-square bound.
[LongWindows](LongWindows.lean) handles the factors $u/(u+\log d_a)$.
Finally [UniformFourier](UniformFourier.lean) bounds the average, the
second moment and one Fourier coefficient. [SignMean](SignMean.lean)
applies Cauchy–Schwarz to the positive and negative parts separately.
[Quantitative](Quantitative.lean) uses the actual square sum in the bound.
The same primitive formula gives $\pi_a(y)-\operatorname{Li}(y)/8=O(\sqrt y\log y)$.
