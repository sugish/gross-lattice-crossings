# Transcendence of both digit-branch densities

**Review draft.** For every prime $p$, both limiting frequencies $\lambda_0,\lambda_1$ of the [two arithmetic offsets](lens-gamma-v60.md) are transcendental. The essential step is a base-$p$ expansion whose digits count strict record **values** across $p-1$ sequences. This is a paper proof using the Adamczewski–Bugeaud theorem. The previous Lean criterion covers the unshifted arithmetic test. The shifted argument and the transcendence conclusion below have not been formalized.

## The expansion

Put $w=p-1$ and let $s$ be the base-$p$ digit sum. For each $0\le t<w$ and integer $r\ge0$ set
$$
f_t(r)=r+\left\lfloor\frac{s(wr+t)}w\right\rfloor
      =2r-v_p((wr+t)!).
$$
The last equality follows from Legendre's formula. Call $r$ a record position if $f_t(r)>f_t(i)$ for all $0\le i<r$, including $r=0$ by convention. Let $d_n$ count those $t$ for which $n$ is a record value. We claim that
$$
p\lambda_0=\sum_{n\ge0}d_n p^{-n-1}. \tag{1}
$$

Recall the retained representatives $R_1$ in the [density proof](lens-gamma-v60.md#density-and-a-finite-error-bound). Write
$$
G(b)=2+\lfloor b/w\rfloor+\lfloor s(b)/w\rfloor.
$$
By nesting, $Z\in R_1$ exactly when there is no $0\le b<Z$ with $p^{G(b)}\mid Z-b$. For $Z=wr+t$, this says precisely that $r$ is a record position for $f_t$.

Indeed a tie with or loss to an earlier index $r-j$ is equivalent to
$$
V=v_p(Z!)-v_p((Z-wj)!)\ge 2j,\qquad 1\le j\le r .
$$
For $b<wj$ maximizing $v_p(Z-b)$, the [window bound](../lean/GrossCrossings/Directional/LensGammaUpper60.lean) gives
$$
V\le v_p(Z-b)+v_p(b!)+v_p((wj-1-b)!).
$$
Set $j_0=1+\lfloor b/w\rfloor$. The last summand is at most $j-j_0$, and $G(b)+v_p(b!)=2j_0$. Hence $p^{G(b)}\mid Z-b$. Conversely a witness $b<Z$ must satisfy $b<wr$, since otherwise $0<Z-b\le t<p$. Therefore $j_0\le r$. For $j=j_0$, the [lower bound](../lean/GrossCrossings/Directional/LensGammaLower60.lean) applies because $b<p^{G(b)}$ and gives $V\ge v_p(Z-b)+v_p(b!)\ge2j_0$.

In particular $G(wr+t)=2+f_t(r)$. Strict records never repeat within one sequence. Summing over $R_1$ in $\lambda_0=1-\lambda_1=\sum_{Z\in R_1}p^{-G(Z)}$ proves (1). There are no carries since $0\le d_n\le w$.

## Long repetitions and no eventual period

Here $d_0=w$ and $d_1=w-1$. Indeed $f_0(1)=2$ and $f_t(1)=1$ for $t>0$, while $f_t(r)\ge r$. Thus $0<p\lambda_0<1$.

The mean digit is $w\lambda_1$. To check this, count $R_1$ on all integers $0\le Z<wH$. The disjoint progressions used in the density proof each contribute $wH/p^{G(b)}+O(1)$ exclusions, with only $O_p(\log H)$ relevant progressions and bounded total tail after the same cutoff $L=\lceil\log_p(wH+1)\rceil$. This leaves $wH\lambda_1+O_p(\log H)$ records. Replacing $r<H$ by $f_t(r)<H$ loses only $O_p(\log H)$ records because $0\le f_t(r)-r\le L$ in this range. Therefore
$$
\frac1H\sum_{n=0}^{H-1}d_n\longrightarrow w\lambda_1\in(w-1,w).
$$

For large $m$ put $M=p^m$. For **both** $c=1,2$ we have
$$
d_{n+cM+1}=d_n
\quad\text{whenever}\quad
m+2\le n,\qquad wn+w-1<M. \tag{2}
$$
Indeed $s(cw)=w$ in both cases, including $p=2$. For $0\le r\le n$ the digits in $cwM+wr+t$ do not overlap, so $f_t(cM+r)=cM+1+f_t(r)$. Earlier indices $i<cM$ have $wi+t<p^{m+2}$ and hence $f_t(i)\le cM-1+m+2<n+cM+1$. A strict record with value $n$ is detected by the first index reaching or exceeding $n$, which occurs by $r=n$. The translated first crossing therefore detects exactly the same decision, even if it overshoots $n$. This proves (2).

If the sequence had an eventual period, the interval in (2) would eventually contain every residue modulo that period beyond the initial transient. The two shifts $M+1$ and $2M+1$ would then preserve the entire periodic tail. They are coprime, forcing a constant tail, contrary to the nonintegral mean.

## Transcendence

Take $U_m$ to consist of the first $m+2$ digits starting at $d_0$, and $V_m$ the next $M+1$ digits. The interval in (2) has length $M/w+O_p(m)$, so for large $m$ the case $c=1$ repeats at least $\lceil(M+1)/(2w)\rceil$ initial digits of $V_m$ immediately after it. The lengths $|V_m|$ increase and $|U_m|/|V_m|\to0$. Together with nonperiodicity this is [Condition $(*)$ of Adamczewski and Bugeaud, §4](https://annals.math.princeton.edu/wp-content/uploads/annals-v165-n2-p04.pdf#page=7) with repetition exponent $1+1/(2w)$. The digits are not eventually all $p-1$, so (1) is the greedy base-$p$ expansion with $a_k=d_{k-1}$. By their [Theorem 5A](https://annals.math.princeton.edu/wp-content/uploads/annals-v165-n2-p04.pdf#page=12), applied to the integer Pisot base $p$ and the expansion (1) in $(0,1)$, $p\lambda_0$ is transcendental. So are $\lambda_0$ and $1-\lambda_0=\lambda_1$.

## Comparison and checks

In base two, [Troi and Zannier](https://www.bdim.eu/item?fmt=pdf&id=BUMI_1999_8_2B_2_397_0#page=3) proved transcendence of the density of the range of $r+s_2(r)$. Here a value must be a strict record. For instance $24+s_2(24)=26$ lies in the range, but $23+s_2(23)=27$ has already occurred, and all inputs below 23 give less than 26. The [generator recursion of Alekseyev and Sloane, Theorem 7](https://arxiv.org/pdf/2112.14365#page=7) concerns preimages of digit addition. No priority claim is made.

In fact the two densities differ strictly. Write $f(r)=r+s_2(r)$ and take any strict record position $k$. Put $B_k=32k+s_2(k)=31k+f(k)$. For $0\le v<32$ we have $f(32k+v)=B_k+f(v)$. Each previous block starts at a value at most $B_k-32$ and reaches at most $B_k+4$ since $f(v)\le36$. Thus $B_k+26$ is in the range but is never a record value, by the example within the block. The $B_k$ are distinct, and the record positions have density $\lambda_1$ by the $w=1$ case above. As $B_k=32k+O(\log(k+2))$, these extra values have density $\lambda_1/32$. The range therefore has density at least $33\lambda_1/32$.

Run `python -B paper/lens-gamma-density-v62.py` with standard Python assertions enabled. The [script](lens-gamma-density-v62.py) bounds both densities by exact rational intervals using 120 blocks and checks the first 100 base-$p$ digits of (1) independently by strict records for $p=2,3,5,7,11$. This finite check tests the normalization and the first 100 digits. Transcendence uses the infinite argument above.
