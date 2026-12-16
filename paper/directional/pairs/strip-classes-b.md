# Prime-product regularity in fixed residue classes

**Proposition.** Fix $Q\ge1$ and $(a,Q)=1$. Let $x=2P$,
$L=\log P$, $h=P^{-t}$, $Y=Ph$, $1/6<t<.1668$, and let $W$ be
fixed, nonnegative, smooth and compactly supported with positive
integral. Assume $W((u-Z)/Y)$ is supported in $(P,2P]$. Set

$$
b_n=\mathbf1_{n\equiv a\bmod Q}W((n-Z)/Y),\qquad
B_*=\sum_{p\ {\rm prime}} b_p .
$$

Then $B_*=(1+O_Q(1/L))Y\int W/(\varphi(Q)L)$ and, uniformly in
the [Ford–Maynard (b.2)](https://arxiv.org/pdf/2407.14368#page=12)
tests at $\theta=.04225$, $\nu=.12415$, $\beta=.1664$,

$$
\sum_{\substack{n=p_1\cdots p_k,\ p_1\le\cdots\le p_k\\
\mathbf v(n)\in T}} b_n f(\mathbf v(n))
=B_*\left(\int_T
\frac{f(\mathbf u)\,du_1\cdots du_{k-1}}{u_1\cdots u_k}
+O_Q(1/L)\right).
$$

Here $v_i(n)=\log p_i/\log n$ and $u_k=1-\sum_{i<k}u_i$.
Consequently a nonnegative combination with coefficients $c_j$,
even with different reduced classes per window, satisfies (b.2).
If $Y\sum_j c_j\gg P/L^C$ for fixed $C\ge0$, it satisfies (b.1)
for any fixed $\varpi>C+1$. Constants may depend on $W$ and $Q$.

**Proof.** For $Q=1$ use [the unrestricted argument](strip-regular.md).
For $Q\ge2$ we prove its box estimate (2) with the product constrained
to the given class and the integral divided by $\varphi(Q)$.

For $u\asymp M$, $M^{.60}\le y\le M$, and any reduced class $b$,
[Thorner–Zaman, §1.2, p. 3](https://arxiv.org/pdf/2108.10878#page=3)
gives, for each fixed $A>0$,

$$
\sum_{\substack{u<p\le u+y\\p\equiv b\bmod Q}}\log p
=\frac{y}{\varphi(Q)}+O_{A,Q}(y(\log M)^{-A}).
$$

Indeed take their endpoint $u+y$, modulus at most $\log(u+y)$
and $\epsilon=1/100$ in the displayed short-interval consequence of
Theorem 1.1 and Remark 1.2. It includes a possible exceptional zero,
and $7/12+\epsilon<.60$. Thus when $M\ge P^{.43}$, the large
variable argument of (2) applies with a factor $1/\varphi(Q)$.
After fixing the other primes, whose product $m$ is a unit modulo
$Q$ for large $P$, the required class is $am^{-1}$. The factor
is independent of $m$. Partial summation works on every subinterval
of length $O(hM)$ since $hM L^{-A-2}\ge M^{.60}$ for large $P$,
and shorter pieces use the trivial bound. The remaining variables
can therefore be integrated as before. This includes $k=1$.

In the case of two long groups and a spare prime, insert

$$
\mathbf1_{\prod p_i\equiv a\bmod Q}
=\frac{1}{\varphi(Q)}\sum_{\chi\bmod Q}
\overline{\chi(a)}\prod_i\chi(p_i).
$$

All the prime ranges start above $P^{.15}$, so the principal
character supplies exactly the unrestricted term divided by
$\varphi(Q)$. For each nonprincipal character the spare factor on
$I\subset[M,2M]$ satisfies, for $M\ge P^{.15}$ and $M\ll P$,

$$
\sup_{|\tau|\le P^{.17}}
\left|\sum_{p\in I}\chi(p)p^{i\tau}\right|
\ll_{A,Q}M L^{-A}.
$$

To see this, use the same Perron contour as in (3) of the
unrestricted argument with $-L'/L(s-i\tau,\chi)$. There is no pole
at $1+i\tau$. For $|\Im(s-i\tau)|\ge10$ use
[Khale, Theorem 1.1](https://arxiv.org/pdf/2210.06457#page=1)
and for bounded heights use nonvanishing on the line $\Re s=1$
and compactness for the finitely many characters. This gives the
required gap on shifting to
$1-c_Q L^{-2/3}(\log L)^{-1/3}$ for sufficiently small $c_Q>0$.
Imprimitive Euler factors have zeros only on $\Re s=0$.
There is no nonprincipal character for $Q=2$.

The two mean-square estimates are unchanged since the twisted
coefficients still have modulus at most $k!$. Hence the
nonprincipal terms cost $O_{A,Q}(Y L^{-A})$ after Fourier
inversion. The convex cutoff and projection measure in §3 of the
unrestricted argument now give the claim. This verifies only the
comparison-sequence hypotheses for fixed $Q$.
