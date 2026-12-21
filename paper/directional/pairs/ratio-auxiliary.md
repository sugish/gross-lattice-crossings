# Single-axis pairs with a positive gap in the projection

Use the [single-axis classification](../spectrum/correction.md#3-counting-the-single-axis-classes).
Suppose $p\ge4096$ is prime and two distinct types agree in primitive
counts below $p/6$, with only one shortest axis and no independent
vector below that threshold. They have the same minimum $d$. Write
$h_X,h_Y$ for the first excesses and $D_X=6h_X-p$, $D_Y=6h_Y-p$.

**Lemma.** If at least one reduced block $(a,b,w)$ satisfies $d<24a$,
then $\max(D_X,D_Y)\le25\min(D_X,D_Y)$.

## 1. Reduction to eight minima

For each endpoint use
$0\le w\le a\le b$, $\gcd(a,b,w)=1$, $d=4ab-w^2\le24a$.
The last inequality uses [Section 3 of the correction proof](../spectrum/correction.md#the-few-extra-single-axis-types-do-not-contribute-pairs),
including its finite orbit check. At $p\ge4096$ any extra type
with $d>24a$ cannot occur in a pair. Thus $a\le7$,
$b\le6+a/4$ and $d\le168$, since $a=8$ would require
$a=b=w=8$ in violation of primitivity. In the
notation of the [fixed-axis test](../spectrum/proof.md#1-fixed-axes-and-the-residue-test),

$$
 dN=4pF(i,j)+(dz+\lambda_1 i+\lambda_2 j)^2,\quad
 F(i,j)=bi^2-wij+aj^2,\quad F(v,u)\equiv-p\pmod d,
$$

$$
 \lambda=(wu-2bv,wv-2au),\qquad
 \begin{pmatrix}2a&w\\w&2b\end{pmatrix}\lambda^t
 \equiv0\pmod d,\qquad \lambda_2^2\equiv-4ap\pmod d .
$$

The only blocks with $d=24a$ are $(1,6,0),(4,7,4),(5,6,0)$
at $d=24,96,120$ respectively. Indeed $w^2=4a(b-6)$.
The only alternative blocks at these minima are $(2,3,0)$ at 24
and $(5,5,2)$ at 96. At 24 the possible residues of $p$ modulo 8
for the two blocks lie in $\{1,7\}$ and $\{3,5\}$ respectively.
At 96 they are $1$ and $3$ respectively. These follow by reducing
$-F(v,u)$ modulo 8, using that it is odd. Thus equality at just
one endpoint is impossible.

Let $a$ now denote the smaller first coefficient of the two blocks
and $\delta=24a-d>0$. The primitive axis contributions agree, so
each excess requires an off-axis vector. Since $\min F=a$ for
the chosen block and the other minimum is at least $a$, the
[directional theorem](../directional.tex) gives

$$
 \frac{\delta p}{d}\le D_X,D_Y\le\frac{25p+726}{23}.
$$

This proves the lemma for $d<23\delta$, since
$23\delta-d=24(\delta-a)\ge24$ and $726d<25p\cdot24$.
Otherwise $\delta\le a$. From $\delta=4a(6-b)+w^2$ we get
either $b=6$ with $1\le w^2\le a$, or $b=7$ with
$4a<w^2\le5a$. The former gives $w=1$ or $(a,w)=(5,2)$
by primitivity, and the latter gives $w=5$, $a=5,6$.
Here are all possible blocks. For the last column one need only try
$a\le a'\le\lfloor\sqrt{d/3}\rfloor$,
$a'\le b'\le\lfloor6+a'/4\rfloor$ and test
$4a'b'-d=w'^2$ with $0\le w'\le a'$.

| $d$ | One block $A$ | Other block $B$ if present |
|---:|---|---|
| 23 | $(1,6,1)$ | $(2,3,1)$ |
| 47 | $(2,6,1)$ | $(3,4,1)$ |
| 71 | $(3,6,1)$ | $(4,5,3)$ |
| 95 | $(4,6,1)$ | $(5,6,5)$ |
| 115 | $(5,7,5)$ | |
| 116 | $(5,6,2)$ | |
| 119 | $(5,6,1)$ | $(6,6,5)$ |
| 143 | $(6,6,1)$ | $(6,7,5)$ |

For $d=115,116$ center the lifts of both coordinate vectors by
choosing $z$ to minimize the absolute label. They complete the axis
to a basis with all norms at most $4pb/d+d/4<p$. The other type
cannot represent all three by [three-norm rigidity](../limits/README.md#1-matrices-short-norms-and-a-common-plane).
Thus each delay is at most
$((24b-d)p+3d^2/2)/d<58p/d$ and $\delta\ge4$ suffices.

## 2. Multiplication by five for the remaining rows

Now $d=24a-1$ and $A=(a,6,1)$. For a projection at layer $m=F(i,j)$
write its label as $L=dz+\lambda_1i+\lambda_2j$. The corresponding
delay is $((24m-d)p+6L^2)/d$. At norms $n<p$ the layer
and $|L|$ are determined by $n$ even across the two types. In fact
$|L|\le\sqrt{dn}<p$ and $L^2\equiv dn\bmod4p$. Two absolute labels
have the same parity and their half-sum times their half-difference
is divisible by $p$. Both factors have absolute value below $p$, so
the labels agree up to sign. All witnesses below have $m\le a+1$
and $|L|\le5d/2$, hence norm divided by $p$ at most
$8/23+25d/(4p)<1$. At a given layer any centered lift with
$|L|\le d/2$ is cheaper than every higher layer since $d^2<16p$.
The projections used are coordinate vectors, hence all their lifts
are primitive. Write $\|r\|_d$ for least absolute residue.

For $a\le5$ a type with block $A$ has only $\pm(0,1)$ at layer
$a$, and $\lambda_1\equiv-12\lambda_2\bmod d$. Two distinct such
types therefore have different $\lambda_2$ up to sign modulo $d$,
since the full label vector up to sign determines the type. Both
first excesses are at layer $a$, with delays between $p/d$ and
$(p+3d^2/2)/d$. Since $d\le143$, their ratio is below 9.
The same argument works for two types with block
$B$ at $d=143$, where $\lambda_1\equiv-5\lambda_2/12\bmod143$.
For two types with block $B$ at $d<143$, the lower bound with
$\delta=24(a+1)-d=25$ already suffices.

Consider different blocks at $a\le5$. Write $t=\|\lambda_2(A)\|_d$.
The first delay from $A$ is $(p+6t^2)/d$ since $B$ starts at
layer $a+1$. At this latter layer $\lambda_2(B)$ satisfies

$$
 \lambda_2(B)^2\equiv-4(a+1)p\equiv25t^2\pmod d .
$$

For $d=23,47,71$ the only possibilities are $\pm5t$ by primality.
The same holds at $95=5\cdot19$ since the root at 5 is zero.
At $119=7\cdot17$ both coordinate vectors in $B$ are at layer 6.
The multiplier $\lambda_1(B)/\lambda_2(B)\equiv-5/12$ is $-1$
modulo 7 and $+1$ modulo 17. The roots are units, so both root
pairs occur. In particular $B$ always has a lift with label $5t$
at layer $a+1$, allowing negation of the vector.

The delay from $B$ is at least $25p/d$, strictly larger than the
delay from $A$ since $d^2<16p$. This lift is missing in $A$.
Indeed $6i^2-ij+aj^2\ge6$ for $i\ne0$
by reduction, and $aj^2=a+1$ is impossible. At $a=5$ the only
projections of value 6 are $\pm(1,0)$, with labels $\pm12t\bmod119$,
different from $\pm5t$ since $t$ is a unit. Thus the delay from $B$
is at most $(25p+6(5t)^2)/d$, as required.

Finally let $d=143=11\cdot13$. At layer 6 the two coordinate
directions in $A$ give both root pairs of $L^2\equiv-24p\bmod143$,
since multiplication by $-12$ changes just the sign modulo 11.
All such $A$ are isometric, using coordinate exchange and negation.
For $A$ against $B$, the latter has only the second coordinate
direction at layer 6. Its whole label class up to sign occurs in
$A$. The other root pair in $A$ gives the first delay
$(p+6t^2)/d$ with $t=\|-12\lambda_2(B)\|_d$.
At layer 7 the first coordinate of $B$ gives

$$
 \lambda_1(B)\equiv-5\lambda_2(B)/12
 \equiv-5\cdot12\lambda_2(B)\equiv\pm5t\pmod{143}.
$$

Here $12^2\equiv1$. The form $6i^2-ij+6j^2$ of $A$ misses 7,
as two nonzero coordinates cost at least 11. Again $D_B\ge25p/d>D_A$
since the layer at 6 on side $B$ is entirely matched. This gives
the same upper bound for the reverse delay and completes the proof.
