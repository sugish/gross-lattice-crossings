# A lower bound on rough cofactors of prime entries

Use the nonnegative odd columns $d_v$ in
[the multiples estimate (2)](cross-weighted-prime.md#1-a-first-moment-on-multiples),
with $X=2P$, $Z=X^{.30}$ and $Y'=X^{.924}$. Here the sifting
threshold is **$z=X^{.075}=Z^{1/4}$**. Write $Q$ for the product
of the odd primes below $z$. Then

$$
   \sum_{\substack{v\le Y'\\(v,Q)=1}}d_v
      \ \ge\ 13.32\log 3-o(1).                                  \tag{1}
$$

The sum includes $v=1$. All terms with $v>1$ come from composite
$n=pv$ with every prime factor at least $z$, since $p>P/Y'>z$
for large $P$.

**Proof.** Set $C=\log Y'+\gamma+\log 2$, where $\gamma$ is Euler's
constant. The multiples estimate and the odd harmonic sum give

$$
 \sum_{\substack{v\le Y'\\d\mid v}}d_v
   =\frac{C-\log d}{d}+r_d,\qquad
 \sum_{\substack{d\mid Q\\d\le Z}}|r_d|=o(1).
$$

Indeed the harmonic endpoint errors sum to $O(Z/Y')$. To cancel
$-\log d$, put the mass $d_v$ at the integer $(v,Q)$. For each
$\ell\mid Q$ prime, add mass $\log\ell/(\ell-1)$ distributed as
$(a,Q)$ for $a$ uniform modulo $Q$ conditional on $\ell\mid a$.
None of this added mass survives sifting. For $d\mid Q$, the
conditional probability that $d\mid a$ is $(d,\ell)/d$. Thus the
new nonnegative sequence has mass on multiples of $d$ equal to

$$
  \frac{C-\log d}{d}+
  \frac{1}{d}\sum_{\ell\mid Q}\frac{\log\ell}{\ell-1}(d,\ell)+r_d
    =\frac{C+J}{d}+r_d,\qquad
  J=\sum_{\ell\mid Q}\frac{\log\ell}{\ell-1}=\log z+O(1),
$$

where both sums are over primes. For squarefree $d\nmid Q$ the
mass on multiples is zero.

Apply [Merikoski, Lemma 14 and the formula immediately above
it](https://arxiv.org/pdf/1811.03008#page=14) at level $Z$ with
model mass $C+J$ and multiplicative density $g(\ell)=1/\ell$ on
primes dividing $Q$, zero otherwise. Mertens' product estimate
gives the required dimension-one bound uniformly for $2\le w<z$,
and $\prod_{\ell<z}(1-g(\ell))\sim 2e^{-\gamma}/\log z$.
The factor two accounts for the omitted prime $2$.
At $s=\log Z/\log z=4$ the lower sieve function is
$f(4)=2e^\gamma\log(3)/4$. Consequently the surviving mass is
at least

$$
  (f(4)-o(1))(C+J)\frac{2e^{-\gamma}}{\log z}-o(1)
    =\left(\frac{.924}{.075}+1\right)\log 3-o(1).
$$

This proves (1). The estimate alone does not bound $d_1$ from below.

## A test with four pairwise coprime integers

Take [the rougher row supply](cross-quartic.md) with $\kappa=.24$.
Let $B=13.32\log 3$. Partition odd $z\le v\le Y'$ into
$N=\lfloor P^{.029}\rfloor$ bins of equal logarithmic width
(assign endpoints consistently). Only $v$ with $(v,Q)=1$ are used.
For each entry $e=(r,p,v)$ put
$$
 n=pv,\qquad t_e=\frac{\log p}{\mathcal M}A_{r,n}
                    \mathbf1_{(n,q(r))=1}.
$$
Here $p$ is prime and $A_{r,n}$ is the unnormalized input.
A pair $e,e'=(s,p',v')$ is good if
$q(r),q(s),n,n'$ are **pairwise coprime**. In particular the
rows and primes differ and the cofactors are distinct.

**Sufficient condition, still open.** If on an unbounded sequence
of scales, for a fixed $\eta>0$,
$$
 N\sum_I \sum_{\substack{e,e'\in I\\\text{good}}}t_e t_{e'}
 \le (13.32\log 3)^2-\eta,                                     \tag{2}
$$
then $d_1\ge\eta/(2B)-o(1)$. The ordered pairs on the left are
entirely composite. This is an alternative to the
[weighted test](cross-distinct.md), using a different cutoff,
different normalization and no Selberg square in the entries.

**Proof.** Let $x_I$ be the total entry mass in bin $I$. For any
fixed $e$ the product $q(r)n$ has boundedly many prime divisors,
all at least $P^{.03}$. For each such prime $\ell$, the rows with
$\ell\mid q(s)$ have $O(1+R/\ell)$ possible indices by the quartic
root count. Each row has mass at most $M_s\log X/\mathcal M$.
The entries with $\ell\mid n'$ have total mass at most
$P^{o(1)}(\ell^{-1}+P^{-.3746875})$ by
[the individual modulus bound](high-count.md#1-a-square-root-error-at-each-modulus)
at $\ell$ on the unit-restricted inputs. If $\ell>2P$ this mass
is zero. Thus bad partners have mass at most $P^{-.03+o(1)}$
even without the bin restriction. Since $\sum_e t_e\le\log X$,
their total cost including $N$ is $P^{-.001+o(1)}$.
Now (1), Cauchy and (2) give
$$
 B-o(1)\le d_1+\sum_I x_I
 \le d_1+\sqrt{N\sum_I x_I^2}
 \le d_1+\sqrt{B^2-\eta+o(1)} .
$$
This proves the stated bound. Any partition into $N$ bins gives
the same implication. No uniformity of the mass across bins is
assumed.

[CrossRough.lean](../../../lean/GrossCrossings/Directional/CrossRough.lean)
checks the finite CRT identity, decomposition and deduction. Its `log_correction`
also checks the dual sign argument for the correction in (1).
Indeed for lower sieve coefficients $\lambda_d$ supported on
squarefree $d\mid Q$, the conditional expectation of
$\sum_{d\mid a}\lambda_d$ given $\ell\mid a$ is nonpositive.
Multiplying each such inequality by $\log\ell/(\ell-1)$ and
summing gives $-\sum_d\lambda_d(\log d)/d\ge J\sum_d\lambda_d/d$.
The distribution of the inputs and the linear sieve remain paper inputs.
