# Strict positivity inside the critical law

**Proposition.** In the notation of the [smoothness proof](critical-smooth.md),
the continuous density $f$ of $Y$ satisfies $f(x)>0$ for every $x>0$,
also after conditioning on any fixed reduced residue class. Thus the
[translated critical law](critical-law.md) has strictly positive density
at every point of $(\mu,\infty)$.

**Proof.** By finite mixing it suffices to fix the class modulo
$\operatorname{lcm}(8,m)$. Write

$$
 Y=\sum_{k\ge2}c_k P_k,\qquad
 P_k=\prod_{q>2}(1-\sigma_{kq}Z_q/q)^{-1},\qquad
 \sigma_{kq}=\left(\frac{-k}{q}\right).
$$

We use $c_k\ll k^{-7/2}$, $c_6>0$ and the independent uniform signs
$Z_q$ at odd primes outside $m$. There is some $y>0$ with $f(y)>0$
because $Y>0$ almost surely and its density integrates to one. Fix a
target $x>0$, set $t=\log(x/y)$ and suppose $t\ne0$.

For each integer $K>\max(m,6)$ take a finite set $F_K$ of primes
$q>K$ such that

$$
 q\equiv1\pmod{8\operatorname{lcm}(1,\ldots,K)},\qquad
 4^j<q\le2\cdot4^j\ \text{for some }j\ge1,\qquad
 |t|\le\sum_{q\in F_K}1/q\le |t|+1/K.
$$

For **fixed** $K$, the prime number theorem in this progression gives
a reciprocal sum $\gg_K 1/j$ on each sufficiently late indicated
interval. Stop at the first crossing of $|t|$. No uniform estimate
in the progression modulus is required.

On the same probability space overwrite $Z_q$ by $\operatorname{sgn}t$
at the primes in $F_K$, obtaining $Y_K$. Its law is the conditional law
given that finite sign prescription. Quadratic reciprocity gives
$\sigma_{kq}=1$ for all $k\le K$ and $q\in F_K$. Thus the new product
over $F_K$ is $\exp(t+O(1/K))$ for $k\le K$, since
$\sum_{q>K}q^{-2}\ll1/K$. For every $k$ both this product and its
inverse are bounded by a constant depending only on $t$.

Let $D_{k,K}$ be the inverse of the original product over $F_K$.
Independence gives

$$
 \mathbb E D_{k,K}=1,\qquad
 \mathbb E D_{k,K}^2=\prod_{q\in F_K}(1+\sigma_{kq}^2/q^2)=1+O(1/K).
$$

Consequently $\|P_k(D_{k,K}-1)\|_1\ll_m K^{-1/2}$ uniformly by
Cauchy–Schwarz and (1) of the smoothness proof. Summing first over
$k\le K$ and bounding both tails by $O_{m,t}(K^{-5/2})$ in $L^1$
gives $\|Y_K-e^tY\|_1\ll_{m,t} K^{-1/2}$.

To pass to densities we need uniformity in $K$. The proof of (1) in the
smoothness note still works with a fixed extra factor $O_t(1)$, since
the total reciprocal sum of the fixed additional primes is bounded.
At each large frequency $T$ take the smoothing block $(X,2X]$ with
$X=2\cdot4^j\in[T^{3/2},4T^{3/2})$. These intervals are disjoint from
all the allowed control intervals. The signs there remain free, and
$X\asymp T^{3/2}$ suffices throughout Sections 2–4 of that proof.
In particular the characteristic functions of $Y_K$ are bounded by
$O_{m,t}((1+|T|)^{-2})$ with a common constant. By dominated convergence
and Fourier inversion their densities converge uniformly to
$u\mapsto e^{-t}f(e^{-t}u)$.

For every fixed $K$, the original density is a finite mixture over
all assignments of the signs in $F_K$, with positive weights. The
identity holds pointwise because each conditional law has a continuous
density, by further finite mixing over reduced residue classes.
If $f(x)=0$, every conditional density must vanish at $x$. Yet the
densities selected above tend there to $e^{-t}f(y)>0$. This proves
the proposition.
