# Large critical moments and a prime average for the class numbers

All statements here are unconditional paper arguments. The lower bound
uses only pairs agreeing below $p/6$. It does not require a tail upper
bound or equidistribution of lattice shapes.

## Large critical moments

Let $t(p)$ be the type number for $B_{p,\infty}$. Choose an ordered pair
$(S,T)$ of distinct types uniformly. Write $h^+(S,T)$ for the first
norm at which the primitive Gross count for $S$ exceeds that for $T$.
Set

$$
W_p=\frac{h^+(S,T)}{(2p)^{2/3}},\qquad
M_s(p)=\mathbb E[W_p^s].
$$

**Proposition.** For every reduced class $c$ modulo $24$,

$$
\limsup_{\substack{p\to\infty\\p\equiv c\bmod 24}}
\frac{M_{9/2}(p)}{\log\log p}\ \ge\ \frac{e^\gamma}{108\pi},
$$

where $p$ runs through primes and $\gamma$ is Euler's constant.
Moreover, for every fixed $K>0$, a positive proportion of the primes
in that class in $(X,2X]$ have $M_{9/2}(p)>K$ for all sufficiently
large $X$. The proportion may depend on $K$.

**Proof of the limsup.** Deuring's type formula
([Xue and Yu, (1.2)](https://arxiv.org/pdf/1809.04316#page=1)) gives
$t(p)=p/24+O(\sqrt p\log p)$. Here and below $h(D)$ denotes the proper
class number of primitive positive binary forms of discriminant $D$.
The [counting argument for the two directions](https://github.com/sugish/gross-lattice-crossings/blob/80db1fc0f8bd652754ee5408bcf214fa4bd0c1b6/paper/directional/limits/counting.md)
gives $h(-96p)/16+O(1)$ **unordered** pairs with both first excesses at
least $p/6$. Both orientations contribute to our lower bound.

For any negative discriminant $D<-4$, write $\chi_D(n)=(D/n)$ for the
Kronecker symbol. The [imaginary quadratic class number formula](https://people.reed.edu/~jerry/361/lectures/iqclassno.pdf#page=36)
and the order class number formula (Cox, *Primes of the Form*
$x^2+ny^2$, Theorem 7.24) give $h(D)=\sqrt{|D|}L(1,\chi_D)/\pi$.
Indeed for $D=f^2D_0$ with $D_0$ fundamental the order formula adds
the factor $f\prod_{\ell\mid f}(1-\chi_{D_0}(\ell)/\ell)$ divided by
the unit index. This index cancels the extra units of the maximal order
when $D_0=-3,-4$. The same Euler factors are absent from the imprimitive
$L$-function. In our case $D_0=-24p$ and $f=2$, so

$$
h(-96p)=2h(-24p)=\frac{2\sqrt{24p}}{\pi}L(1,\chi_{-24p}).
$$

It follows that

$$
M_{9/2}(p)\ \ge\
\frac{h(-96p)/8+O(1)}{t(p)(t(p)-1)}
\frac{p^{3/2}}{2^3 6^{9/2}}
=\frac{L(1,\chi_{-24p})}{36\pi}+O\left(\frac{\log^2 p}{\sqrt p}\right).
$$

The absolute error uses $L(1,\chi_D)\ll\log |D|$, by periodicity and
partial summation.

Apply [Brink, Moree and Osburn, Theorem 3.1](https://arxiv.org/pdf/1003.1094#page=6)
with $d=24$, $\lambda=(-1)^{(c-1)/2}$ and $\Delta=-24\lambda$.
Both choices of $\Delta$ are fundamental discriminants. In their
notation $p^*=\lambda p$, so $\Delta p^*=-24p$. The local factor at
each $\ell\mid24$ is $1-1/\ell$, giving
$\limsup L(1,\chi_{-24p})/\log\log p\ge e^\gamma/3$ in the specified
class. This proves the stated limsup. The positive proportion follows
below from an independent average argument.

## Prime average

Let $A,B>0$ be fixed. Write $L=\log X$, take $8\mid M$, $M\le L^A$,
$(c,M)=1$, and let $1\le a\le L^A$ be an integer such that $-ap$ is
a discriminant for primes $p\equiv c\bmod M$ in $(X,2X]$. Fundamental
discriminants are not required. Let $\mathbb E_{X,c,M}$ denote the
uniform average over those primes. In particular one may take $M$
fixed and allow any $a\le16\log X$ for sufficiently large $X$ by
choosing $A=2$.

**Lemma.** Define

$$
P(a,c,M)=\prod_{\ell\mid M}
  \left(1-\frac{(-ac/\ell)}{\ell}\right)^{-1}
  \prod_{\ell\nmid Ma}(1-\ell^{-2})^{-1},
$$

where $\ell$ runs over primes and the symbol at $2$ is Kronecker.
Uniformly for the above parameters,

$$
\begin{aligned}
\mathbb E_{X,c,M}\,L(1,\chi_{-ap})
 &=P(a,c,M)+O_{A,B}(L^{-B}),\\
\mathbb E_{X,c,M}\,L(1,\chi_{-ap})^2
 &=P(a,c,M)^2\prod_{\ell\nmid Ma}(1+\ell^{-2})
   +O_{A,B}(L^{-B}).
\end{aligned}
$$

In particular $P(a,c,M)\le\zeta(2)\prod_{\ell\mid M}(1+1/\ell)$.
For fixed $M$ the normalized mean of $h(-ap)/\sqrt{ap}$ has main
term $P(a,c,M)/\pi$. The implied constants in the lemma may be
ineffective.

**Proof.** Put $Y=L^{2B+2A+14}$ and $D=\sqrt X\,L^{A+B+8}$.
By the [Pólya–Vinogradov inequality, Theorem 3.7](https://tigerweb.towson.edu/akumchev/distributionofprimesnotes.pdf#page=49)
for nonprincipal characters, truncating at $D$ costs
$O(\sqrt{ap}\log(ap)/D)=O(L^{-B-6})$ pointwise. This also works for
imprimitive characters since the bound uses the modulus.

To truncate further, over **all** integers $X<m\le2X$ set
$b_m(n)=(-am/n)$. On expanding the square one obtains

$$
\sum_{X<m\le2X}\left|\sum_{Y<n\le D}\frac{b_m(n)}n\right|^2
\ll X\frac{\log(2Y)}{Y}+D\log(2D).
$$

For $nn'$ square, write $n=r u^2$, $n'=r v^2$ with $r$ squarefree.
The sum of $1/(nn')$ over these pairs is at most a constant times

$$
\sum_{r\le Y}\frac1{rY}+\sum_{r>Y}\frac1{r^2}
\ll\frac{\log(2Y)}Y.
$$

For $nn'$ nonsquare the product in the inner sum is a constant of
absolute value at most one times $(m/(nn'))$. This is a nonprincipal
character modulo $nn'$ for odd $nn'$, or modulo $8nn'$ for even
$nn'$. Some prime occurs to odd exponent and supplies a nontrivial
local character, including the character modulo $8$ if that prime
is $2$. Pólya–Vinogradov now gives $O(\sqrt{nn'}\log(2D))$, and
$\sum_{n\le D}n^{-1/2}\ll\sqrt D$ gives the claimed total.

Use the prime-counting form of the Siegel–Walfisz theorem
([Montgomery and Vaughan, Corollary 11.21, (11.37)](https://personal.science.psu.edu/rcv4/personal/Publications/MNTI/15.0_pp_358_396_Primes_in_arithmetic_progressions_II.pdf#page=25)).
For any
fixed $F,G>0$ the number of primes in a reduced class modulo $q\le L^F$
in $(X,2X]$ is $\int_X^{2X}dt/\log t$ divided by $\varphi(q)$, with
error $O_{F,G}(X L^{-G})$. In particular there are
$\gg_A X/L^{A+1}$ primes in our average. Restricting the nonnegative
square sum to these primes therefore shows that the root mean square
error on truncating at $Y$ is $O_{A,B}(L^{-B-5})$. Both the truncated
sum and the original value are $O_{A,B}(L)$, so this controls the
errors for both moments.

For either moment, expand the short sums and write $u$ for the product
of the one or two indices. Apply Siegel–Walfisz to the reduced classes
modulo $8Mu$ lying over $c\bmod M$. Here $u\le Y^2$, so we may take
$F=5A+4B+30$. After division by the prime count the error per tuple
is $O_{A,B,G}(L^{F+A+1-G})$. There are at most $8Mu$ classes and the
sum of tuple weights is $O((1+\log Y)^2)$, so taking $G>F+A+B+5$
suffices. The main term is exactly the average over units above $c$.

By the Chinese remainder theorem this last average is modeled by
multiplicative values $Z(n)$ with independent prime values. Use the
fixed sign or zero $Z(\ell)=(-ac/\ell)$ at $\ell\mid M$, zero at
$\ell\mid a$ outside $M$, and equiprobable signs everywhere else.
Indeed the fixed residue modulo $8$ handles $2$ and the uniform units
modulo each free odd prime give the two signs equally often.
Consequently $\mathbb E Z(u)$ vanishes unless every prime outside $M$
has even exponent in $u$.

Extending the short sums to infinity after expectation is absolutely
convergent. If any index exceeds $Y$ then $u>Y$. Write $u=r v^2$ with
$r\mid\operatorname{rad} M$ squarefree. For either moment the discarded
absolute sum is bounded by

$$
\sum_{r\mid\operatorname{rad} M}\sum_{rv^2>Y}
   \frac{\tau(rv^2)}{rv^2}
\ll_\delta Y^{-1/2+\delta}
     \sum_{r\mid\operatorname{rad} M}r^{-1/2}
\ll_\delta Y^{-1/2+\delta}\sqrt M
$$

for any fixed $0<\delta<1/2$, using $\tau(u)\ll_\delta u^\delta$.
Choose $\delta$ small in terms of $A,B$. This is $O_{A,B}(L^{-B})$.
The Euler factors of the resulting expected moments at each free
prime are $(1-\ell^{-2})^{-1}$ and
$(1+\ell^{-2})(1-\ell^{-2})^{-2}$, respectively. All other factors
are deterministic. This proves the lemma.

## Positive proportions

Fix a reduced class $c\bmod24$ and $K>0$. For $y$ large but fixed,
take $M=24\prod_{5\le\ell\le y}\ell$ over primes and extend $c$ to a
reduced class $c'\bmod M$ with $(-24c'/\ell)=1$ at each added prime.
Then

$$
P(24,c',M)=\zeta(2)(1-2^{-2})(1-3^{-2})
           \prod_{5\le\ell\le y}(1+1/\ell)\longrightarrow\infty.
$$

Choose $y$ so $P=P(24,c',M)>72\pi(K+1)$. For
$V=L(1,\chi_{-24p})$ on this progression the lemma gives
$\mathbb E V=P+o(1)$ and $\mathbb E V^2\le\zeta(2)P^2+o(1)$.
By Cauchy–Schwarz,

$$
\Pr(V>P/2)\ge\frac{(\mathbb E V-P/2)^2}{\mathbb E V^2}
             \ge\frac1{4\zeta(2)}+o(1).
$$

Such primes satisfy $M_{9/2}(p)>K$ for large $X$. The extended class
accounts asymptotically for $\varphi(24)/\varphi(M)$ of the primes in
the original class, proving the remaining assertion of the proposition.
