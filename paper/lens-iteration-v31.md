# Iterating the Euler obstruction with independent orientations

Fix an odd prime $p$ and use reduced topological complexity. Write
$T_p(m)=\mathrm{TC}(S^{2m+1}/C_p)$ for the scalar action and put
$\Delta_p(m)=T_p(m)-T_p(m-1)$.
We give an alternative to the iteration with logarithmic loss. At each
Postnikov stage we choose fresh orientations and use the transfer only
in that stage. The induction passes down to a lower cutoff by testing
whether certain twisted Euler classes vanish.

## Bound and choice of cutoffs

For $a\ge1$ put $q=p^a$, $h=2(p-1)$ and
$u=\lceil\log_p(1+(p-1)a)\rceil$. Since $1+(p-1)a\le p^a$, we have
$1\le u\le a$. Choose $N\ge0$ maximal with $u\binom{N+2}{2}\le a$.
Define
$$
L_{-1}=a,\qquad L_i=u\binom{N-i+1}{2},\qquad
d_i=L_{i-1}-L_i\quad(0\le i\le N).
$$
We claim
$$
\boxed{\Delta_p(q)\ge hL_0+4},\qquad
(a-L_0)^2<8ua.
$$
This gives $\Delta_p(q)\ge 2(p-1)a-O_p(\sqrt{a\log a})$.

Indeed $L_N=0$, $d_0\ge u(N+1)$ and $d_{i+1}=u(N-i)$ for $i<N$,
so $d_i\ge d_{i+1}+u$. Maximality gives $d_0<u(2N+3)$. Thus
$$
d_0^2<2Nud_0+3ud_0
\le 8uL_0+2u^2N+3ud_0
\le 8u(L_0+d_0)=8ua.
$$

## The induction statement

Set $C=1+(p-1)L_0$, $K=2q-C$ and $B=(S^{2q-1}/C_p)^2$.
Let $\mu_1=\lambda_1^\vee$, $\mu_2=\lambda_2$ for the two character
lines, and $\xi=\mu_1\otimes\mu_2$. Put $P_i=p^{L_i}$, $Q_i=q/P_i$
also for $i=-1$. For $0\le i\le N$ set
$w_i=hL_i$ and $R_i=\tau_{\le w_i}\mathbb S$.
We have $C<q$, $C\le p^u$ and $P_{i-1}\ge C$ for every such $i$.

Let $H_i$ be the assertion that the twisted $R_i$-Euler class on $B$
vanishes for every bundle of the following form, where multiples denote
direct sums.
$$
kP_{i-1}\mu_1\oplus \ell P_{i-1}\mu_2
\oplus\ \big((j+1)P_{i-1}-C\big)\xi,
\qquad k+\ell+j=2Q_{i-1}-1,\quad k,\ell,j\ge0.
$$
All have complex rank $K$. For $H_N$ the coefficients are $H\mathbb Z$.
With $P=P_{N-1}$, $x=c_1(\mu_1)$ and $y=c_1(\mu_2)$, the Euler class is
$$
(x^P)^k(y^P)^\ell(x^P+y^P)^j(x+y)^{P-C}.
$$
Indeed $px=py=0$ and $P$ is a power of $p$. Each expanded term contains
$x^q$ or $y^q$ by the sum condition, and both vanish by dimension.
This also covers $N=0$.

## From $H_{i+1}$ to $H_i$

Fix $i<N$ and write $M=p^{d_i}$, so $P_{i-1}=MP_i$ and
$Q_i=MQ_{i-1}$. We use the orientation, filtration and
transfer calculations of [the main note, §§3–5](lens-jumps-v31.md).
Here $F^r$ denotes the image of cohomology with coefficients in
$\tau_{\ge r}R_i$, retaining any twists.
At cutoff $w_i$ we can orient blocks of size $P_i$ since
$w_i=2(1+(p-1)L_i)-2$. Choose orientations pulled back from the
universal character and normalized in integral cohomology. Write
$$
X=e_{R_i}(P_i\mu_1),\quad Y=e_{R_i}(P_i\mu_2),\quad
Z=e_{R_i}(P_i\xi),\quad E=Z-X-Y,\quad W=e_{R_i}((P_i-C)\xi).
$$
Then $X^{Q_i}=Y^{Q_i}=0$ and $E\in F^2$, so $E^C=0$ since $2C>w_i$.
Keep the twist of $W$. The class in $H_i$ becomes
$$
X^{Mk}Y^{M\ell} Z^{M(j+1)-1}W.
$$

Expand $Z=X+Y+E$ with respective exponents $x,y,r$ and put
$A=Mk+x$, $D=M\ell+y$. We need only treat $A,D<Q_i$ and $r<C$.
Since $A+D+r=2Q_i-1$, the positive integers
$\alpha=Q_i-A$ and $\beta=Q_i-D$ satisfy $\alpha+\beta=r+1$.
In particular $1\le r<C\le p^u\le M$, and
$A=Q_i-\alpha\ge M-r\ge1$.

The multinomial coefficient contains $\binom{x+y}{x}$. For every
$p^v>r$ with $v\le d_i$, the residues of $x,y$ are
$p^v-\alpha,p^v-\beta$ since $M\mid Q_i$. Their sum is at least $p^v$.
Kummer's theorem therefore gives
$$
\nu_p\binom{x+y}{x}\ge d_i-\lfloor\log_p r\rfloor
\ge d_{i+1}+1=:s.
$$

Now $U=X^A Y^D E^rW$ maps to zero over $R_{i+1}$. Indeed expanding
$E=Z-X-Y$ expresses $U$ as a sum of multiples of $X^bY^cZ^eW$
with $b+c+e=2Q_i-1$. After coefficient reduction these are the classes
in $H_{i+1}$ expressed using the reduced orientations. Vanishing of the
twisted classes is independent of those choices. The fiber of
$R_i\to R_{i+1}$ is $\tau_{\ge w_{i+1}+1}R_i$, so
$U\in F^{w_{i+1}+1}$ with its residual twist.

For the transfer class $t=p-\mathrm{Tr}(1)$ pulled back along $\mu_1$,
we have $pX=tX$ and $t^s\in F^{sh-1}$. Since $A\ge1$,
$$
p^s U=t^s U\in F^{sh+w_{i+1}}=F^{w_i+h}=0.
$$
This kills the term with its coefficient and proves $H_i$.
No transfer lift between cutoffs is needed.

Finally $Q_{-1}=1$, so $H_0$ includes $e_{R_0}(K\xi)=0$.
Since $w_0=2C-2$, the detection and planner arguments of the main note
give $T_p(q-1)\le 4q-2C-1$. The known value at $q$ is
$4q+1$, giving $2C+2=hL_0+4$ as claimed.

**Formal scope.** The conditional algebraic step is `LensStep31.step`.
Its two ideals encode annihilation of $W$ before and after reduction.
`LensStair31.d_drop` and `LensStairSize31.first_sq_lt` verify the
numerical estimates. The geometric and spectral inputs are arguments
on paper.
