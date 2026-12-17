# Restricting the rough quartic rows to cubefree moduli

For $R=P^{1/8}$ and fixed $\kappa>0$, among the
[prime rows](strip-balanced-supply.md)
$$
 r\equiv1\bmod36,\qquad
 q(r)=(13r^4+2r^2-3)/12,\qquad
 1.2P\le3q(r)^2\le1.8P,\qquad P^-(q(r))>R^\kappa ,
$$
at most $O_\kappa(R^{1-\delta})$ have a prime cube dividing
$q(r)$, for some $\delta>0$. The bound even counts composite
indices $r$ satisfying these conditions.

Thus in the [balanced test](strip-balanced.md#1-the-two-tests)
one can discard all such rows at a power-saving cost. This permits
estimates restricted to cubefree conductors. Prime squares may
still divide the modulus.

## 1. An upper weight with the same main term

Put $F(X)=q(36X+1)$. This is an integer polynomial since the
constant term is $1$ and $12\mid36$. In particular it has no
fixed prime divisor. To check irreducibility, the roots of
$13z^2+2z-3$ are $(-1\pm2\sqrt{10})/13$.
Either root generates $\mathbb Q(\sqrt{10})$ and has norm $-3/13$,
so cannot be a square in that field. Adjoining its square root
therefore has degree four over $\mathbb Q$. The invertible affine
change of variable preserves irreducibility.

Let $\rho(d)$ count the roots of $F$ modulo $d$.
By [Reuss, *Power-free values of polynomials*, Theorem 2](https://arxiv.org/pdf/1307.2802#page=2),
applied at **integer arguments** in degree four, for some $\delta_0>0$
$$
 \#\{1\le n\le X:F(n)\ \text{cubefree}\}
 = c_F X+O(X^{1-\delta_0}),\qquad
 c_F=\prod_\ell\left(1-\frac{\rho(\ell^3)}{\ell^3}\right).
$$
Here and below $\ell$ runs over primes. We need to detect the
exceptional rough values rather than just count all cubefree values.

Take $X=\lceil 2R\rceil$ so that every relevant $r=36n+1$ is
covered for large $R$. Put $D=R^{\min(\kappa/2,1/4)}$ and
$$
 U(n)=\left(\sum_{\substack{d\le D\\d^3\mid F(n)}}\mu(d)\right)^2.
$$
This nonnegative weight is one both on cubefree values and on
values with least prime factor above $R^\kappa$. On squarefree
$m$, $\rho(m^3)\ll m^{o(1)}$ by the Chinese remainder theorem
and simple-root lifting away from the finitely many primes dividing
the leading coefficient or discriminant of $F$.
Expanding the square and counting residue classes gives
$$
 \sum_{1\le n\le X}U(n)
 =X\sum_{d,e\le D}\mu(d)\mu(e)
       \frac{\rho([d,e]^3)}{[d,e]^3}
       +O(D^{2+o(1)}),
$$
where $[d,e]$ denotes the least common multiple.
For squarefree $m$ the unrestricted sum of $\mu(d)\mu(e)$
over $[d,e]=m$ is $\mu(m)$, by the three local choices with
weights $-1,-1,+1$ at each prime. The unrestricted main coefficient
is therefore $c_F$. The total omitted coefficient is at most
$$
 \sum_{\substack{m>D\\m\ \mathrm{squarefree}}}
        3^{\omega(m)}\rho(m^3)/m^3 \ll D^{-2+o(1)}.
$$
Subtracting the cubefree count leaves a nonnegative upper bound
for the number of rough values divisible by a prime cube, of size
$$
 O\left(X^{1-\delta_0}+X D^{-2+o(1)}+D^{2+o(1)}\right).
$$
This proves the claimed power saving.

## 2. Effect on the bilinear estimate

Write $K$ for the number of selected rows, with
$K\gg R/(\log R)^5$ for sufficiently small $\kappa$.
The [row masses](strip-balanced-model.md#1-rows-and-weights)
are comparable, and each row contributes $O(P/K)$ to the
total mass of $a+b$. For $|\xi_u|,|\kappa_v|\le P^{o(1)}$
each integer contributes to the bilinear sum with total coefficient
bounded by $\tau(n)P^{o(1)}=P^{o(1)}$. The discarded rows thus cost
$O(P^{1-\delta'})$ for some $\delta'>0$. Renormalizing the retained
rows changes the answer by at most the same order, since the lost
fraction of the normalizing mass is power small.

In particular one may first discard these rows, then apply the
[character projection](strip-balanced-characters.md) to the retained
family. This argument controls the original positive weights on
discarded rows. It does not bound arbitrary subsums of their character
expansions term by term.
