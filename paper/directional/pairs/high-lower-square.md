# Low conductors in the prime sum and square multipliers

Use the [rotation notation](high-limit-rotation.md#1-statements),
with the same windows, smooth weights and rounding indicator throughout.
In particular $R=P^{1/8}$, $q=q(r)\asymp P^{1/2}$ is odd with
$P^-(q)>R^\kappa$, $H=P^{0.249875}$, $J=P^{0.24975}$,
$Y_r=4qH$, $M_r\asymp JH$, and $B_P\sim2P/\log P$.
Set $a_j=-4j^2\bmod q$ and $s_n=(n-Z_r)/Y_r$. Here
$j\in\mathcal J_r$ includes both the rounding and unit conditions.
Let $\lambda_r$ be arbitrary multipliers, possibly different in
each row. A nonunit multiplier switches off that row. Define
$$
 \mathcal P_r(\chi,\lambda_r)=
 \frac{\overline{\chi(\lambda_r)}}{\varphi(q)}
 \sum_{j\in\mathcal J_r}\overline{\chi(a_j)}
 \sum_{\substack{p\ {\rm prime}\\p\equiv3\bmod4}}
      \chi(p)V_{r,j}(s_p).
$$
Thus $Q_r(\lambda_r)=\sum_{\chi\bmod q}\mathcal P_r(\chi,\lambda_r)$.
Write $g(\chi)=\operatorname{cond}(\chi^2)$.

**Prime projection at the original multiplier.** For some fixed $c>0$,
$$
 \frac P{\mathcal M}\sum_r
 \left|\sum_{\substack{\chi\bmod q,\ \chi\ne\chi_0\\
                         g(\chi)\le P^{0.3328}}}
                 \mathcal P_r(\chi,\lambda_r)\right|
                       \ll P^{1-c}.                               \tag{1}
$$
In particular this holds at $\lambda_r=1$ and includes the
nonprincipal quadratic characters. The absolute value comes
**after** summing the characters. This statement is about primes
themselves. The cutoff differs from the one in the fixed
signed test.

**Simultaneous estimates on squares.** Fix $0.25025<\alpha\le1$
and $P^\alpha\le A\le P$. Put
$$
 s=\min(0.06,16\alpha-4),\qquad \delta=(s-0.004)/32 .
$$
For either $i=1$ or $i=2$, outside $O(A P^{-2\delta+o(1)})$
positive integers $k\le A$, one has simultaneously
$$
                  Q(k^i)\sim B_P,\qquad F(k^i)=o(B_P).             \tag{2}
$$
For squares the exceptional fraction refers to $k$ itself.
A density estimate on all multipliers would not give this.
For ordinary multipliers this removes the roughness restriction
on the exceptional-set exponent in the [pooled theorem](high-limit-pooled.md).
The principal term still has an unspecified relative $o(1)$,
and the power in (1) can depend on $\kappa$. Neither (1) nor (2)
rules out $k=1$ as an exception. The rotated prime counts in (2)
do not establish a claim about the lattice witnesses.

## 1. A long progression in one variable

Write $G=P^{0.3328}$ and
$$
 C_d(t)=\varphi(d)\mathbf1_{t\equiv1\bmod d}
          \prod_{\substack{\ell\mid q,\ \ell\ {\rm prime}\\\ell\nmid d}}
                       \left(1+\left(\frac{t}{\ell}\right)\right).
$$
On units the unnormalized kernel for the sum in (1) is
$$
      \sum_{\substack{g\mid q\\g\le G}}\sum_{d\mid g}
                  \mu(g/d)(C_d(t)-1),
       \qquad t=n(\lambda_r a_j)^{-1}\bmod q,                       \tag{3}
$$
by the [local orthogonality formula](strip-balanced-characters.md#5-a-test-using-only-congruences).
Subtracting $1$ from every $C_d$ subtracts the principal character
exactly once. Keep the unit restrictions.

Let $n=mv$ with $m\le P^{1/3}$. We can assume $m$ odd and a unit
modulo $q$. On any interval of $v$, retaining $(v,q)=1$ and
$mv\equiv3\bmod4$, each term $C_d(t)-1$ sums to
$O(P^{o(1)}\sqrt{qd})$. To see this, the constant term in the
expanded product imposes one class of $v$ modulo $4d$, with
coefficient $\varphi(d)$. Excluding nonunits at the primes
outside $d$ by inclusion-exclusion gives density
$$
 \frac{\varphi(d)}{4d}\prod_{\ell\mid q,\ \ell\nmid d}
                   (1-1/\ell)=\frac{\varphi(q)}{4q},
$$
where the product runs over primes. This cancels the density of
the subtracted term, with error $O(d P^{o(1)})$. Every other term
uses a primitive quadratic character of squarefree conductor
$1<f\mid q/d$ coprime to $d$. Including the remaining unit conditions
by inclusion-exclusion leaves progressions of step coprime to $f$.
On each progression the bound is $O(\sqrt f\log(2f))$ by completing
the nonprincipal character, using the primitive Gauss sum.
Multiplication by $\varphi(d)$ gives the asserted bound even for
$q$ containing prime powers.

The same estimate with a subpower loss holds with the weight
$V_{r,j}(s_{mv})$ and an optional factor $\log v$, by partial
summation. It also allows $m^{-w}v^{-w}$ for $0\le w\le3$.
Since $\#\mathcal J_r\ll J$, summing over $m\le P^{1/3}$ with
arbitrary divisor-bounded coefficients, then normalizing by the
row mass, costs
$$
 \ll P^{o(1)}\frac{P^{1/3}\sqrt{qG}}{qH}
       \ll P^{1/3+0.25+0.1664-0.749875+o(1)}.                     \tag{4}
$$
The exponent before the subpower term is $-17/120000$.

## 2. The two-variable range

We need the bilinear version of (1) for a block $U\le u<2U$,
$P^{1/3}/2\le U\le\sqrt{2P}$, $V=P/U$, with $uv$ in place of
the prime and common coefficients $\alpha_u\beta_v$ of size
$P^{o(1)}$. Real or complex row scalars of modulus at most one
are allowed since we take absolute values after the inner sums.
We detail the changes to the [character estimates](strip-balanced-characters.md)
because the starting scale here is smaller.

* For $g=1$ and $\chi\ne\chi_0$, use Sections 1–3 there on the
  quadratic terms only. The unit and smoothing errors were bounded
  by absolute values and divisor counts. The scalar
  $\overline{\chi(\lambda_r)}$ is constant in both factors.
  After the replacement by the primitive quadratic characters
  their average over positions uses $V\gg P^{1/2}$, unchanged here.
  The shorter interval has length $\lfloor U/P^{0.251125}\rfloor$,
  still growing by a power. The proof estimates the sum of the
  absolute longer-factor sums over boxes and rows, so these scalars
  and the row absolute values are harmless. In particular this step
  only needs the original full set of rows for the Gram bound,
  allowing zero scalars on switched-off rows.
* For $1<g\le P^{0.28}$ repeat Section 4 there. In its notation
  $X=U/P^{0.250125}$, $Y=V/P^{0.250125}$, $XY=H^2$,
  $X\gg P^{1/3-0.250125}$, $Y\gg H$. For $g\le P^{0.1}$,
  use $rg$ in the numerator of its (9). The extra square-root
  factor is at worst $O(P^{(0.1-1/3+0.250125)/2})$, still giving
  a saving since $rg\le O(P^{0.225})$ and $J=P^{0.24975}$.
  Above $P^{0.1}$ the $H/\sqrt g$ part there saves a power using
  these $X,Y$. The $\sqrt g$ part costs at most
  $P^{-0.24975+o(1)}(\sqrt g+g/\sqrt X+g/\sqrt Y+g^{3/2}/H)$,
  again a power saving.
* For $P^{0.28}<g\le G$ repeat the
  [short-factor shift estimate](strip-character-shift.md).
  We have $g<U$. Its completion has $N=H/d\ge Hg/q\gg P^{0.029875}$
  for its inclusion-exclusion divisor $d$ and $L_0=dg/H>1$.
  The same common intervals and summable Fourier coefficients
  therefore give its (3). With the present $X,Y$ this is
  $$
  \ll P^{0.000125+o(1)}
       \left(P^{0.3328-1/3+0.00025}
                  +P^{2\cdot0.3328-0.749625}\right)^{1/2}.
  $$
  This saves a power since $0.3328<1/3-0.0005$.

All three estimates are uniform in the multipliers and allow
independent interval cuts on either factor.

## 3. From the two estimates to primes

Write $z=P^{1/3}$ and split arithmetic functions at $z$ by subscripts.
For $n>P$ the elementary convolution identity
$$
 \Lambda=\mu_{\le z}*\log-\mu_{\le z}*\Lambda_{\le z}*1
                        +(\mu_{>z}*1)*\Lambda_{>z}
$$
follows from $\log=1*\Lambda$ and $\mu*1$ being the unit for
Dirichlet convolution. The omitted $\Lambda_{\le z}$ vanishes here.
Use Section 1 on the first term and on the second term when
$m\le z$ is the argument of $\mu_{\le z}*\Lambda_{\le z}$.
Otherwise $z<m\le z^2$ and $v=n/m>z$, so Section 2 applies.
In the last term both arguments exceed $z$. In each bilinear
application split the first factor at $\sqrt{2P}$, interchange
the factors above that point, and use dyadic blocks. Indeed on
the support at least one factor is at most $\sqrt{2P}$. All new
cuts are separate, and the coefficients are divisor-bounded
up to logarithms.

For the weight $\Lambda(n)/\log n$ insert
$1/\log n=\int_0^3 n^{-w}\,dw+n^{-3}/\log n$.
The integral merely changes the separate coefficients and the
tail is negligible by absolute values. It remains to remove
proper prime powers. There are $O(\sqrt P\log P)$ such integers.
For each $n$ the raw kernel in (3) has size $\ll G P^{o(1)}$,
and at most one row contributes by the disjoint windows.
Using $O(J)$ possible $j$, the normalized total is at most
$$
           P^{o(1)}\sqrt P\,\frac P{\mathcal M}\frac{JG}{P^{1/2}}
                       \ll P^{0.375375+0.24975+0.3328+o(1)}=o(P).
$$
This saves a fixed power. Together with (4) and Section 2 it proves (1).

## 4. Applying the pooled bound to squares

For $1\le k\le A$ take $\lambda_r=k^i$ for every row. The principal
component of the prime count is $(1+o(1))B_P$ uniformly, by
[the same row prime number theorem and nonunit estimate](high-lower-rotations.md#4-duality-and-the-common-set-of-multipliers).
Both powers of $k$ switch off precisely the same rows as $k$.
Use (1) on the nonprincipal terms with $g\le G$. For the others,
and for the high projection of $D_P$, repeat the duality argument
in the same reference. With $\sum_{k\le A}|\xi_k|^2\le A$ the
multiplier polynomial now is
$$
                 L_{\chi^i}=A^{-1}\sum_{k\le A}\xi_k\overline{\chi^i(k)} .
$$
For $i=1,2$ the conductor of $\chi^i$ is at least $g>G>R$.
The number of preimages under $\chi\mapsto\chi^i$ on each row
is at most $2^{\omega(q)}=O_\kappa(1)$ by the odd prime powers.
Thus the [pooled fourth moment](high-limit-pooled.md) holds with
the same saving $R^{-s+o(1)}$. The two other moments are unchanged.
It follows that both $F(k^i)$ and the remaining prime projection
have root mean square at most $P^{1-\delta+o(1)}$. At threshold
$P/\log^2 P$ the exceptional count in (2) follows. A union bound
even gives both exponents $i$ for the same good integers $k$.
