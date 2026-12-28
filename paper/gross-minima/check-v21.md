# A finite replay of the signed sum across distinct minors

The [script](check_joint_v21.py) computes the actual signed expression
[(8) in the denominator reduction](diagonal-v20.md#6-what-remains)
from integer lattice points, including the center phase. It computes
the same quantity by scanning overlaps of arcs on a circle. Neither
route uses a Poisson expansion, a Gauss sum formula or a cancellation
hypothesis. The [earlier phase check](check_cross_v20.py) tests individual
arithmetic factors of a dual expansion.

Run `python -I -B paper/gross-minima/check_joint_v21.py` from the
repository root with Python 3.10 or later. Only the standard library
is needed. A discrepancy raises an exception.

## Results

Each row includes **both orders** of every retained pair. Let
$z_{ll'}=A_D(\theta_l)\overline{A_E(\theta_{l'})}
 e(n_0(\theta_l-\theta_{l'}))$ and
$t_{ll'}=(1-8N\|\theta_l-\theta_{l'}\|)_+$, with $e(x)=\exp(2\pi i x)$.
The signed column sums $t_{ll'}\Re z_{ll'}$ for $D\ne E$. The next
two sum $t_{ll'}|\Re z_{ll'}|$ and $t_{ll'}|z_{ll'}|$, respectively.
The diagonal $\sum_l|A_D(\theta_l)|^2$ is shown separately. All entries
are raw values, before multiplication by eight or division by $(Th)^2$.

| $R$ | parity of $(x,y)$ | signed (8) | absolute real parts | absolute products | diagonal |
|---:|:---:|---:|---:|---:|---:|
| 8 | 00 | 0.00377013 | 0.00377013 | 0.00566506 | 0.10126747 |
| 8 | 01 | 0.02326941 | 0.02338515 | 0.03540663 | 0.63292167 |
| 8 | 10 | 0.01681215 | 0.01689577 | 0.02558129 | 0.45728591 |
| 8 | 11 | -0.03943525 | 0.03994482 | 0.05269579 | 1.42770432 |
| 16 | 00 | 0.53828822 | 0.62619403 | 0.77270270 | 6.71526050 |
| 16 | 01 | 0.39160597 | 0.51058431 | 0.64446873 | 5.57594129 |
| 16 | 10 | 0.33649096 | 0.45858993 | 0.57913676 | 5.02352808 |
| 16 | 11 | 0.02412164 | 0.72841515 | 0.95520253 | 14.62963440 |
| 32 | 00 | 1.94752416 | 2.29818826 | 3.24057389 | 9.90219046 |
| 32 | 01 | 0.31886006 | 0.53164209 | 0.79474205 | 3.82014962 |
| 32 | 10 | 0.35004243 | 0.57828914 | 0.86662989 | 4.08922226 |
| 32 | 11 | -0.01167625 | 0.63430003 | 0.94927871 | 5.61019731 |

At $R=32$ with odd coordinates the positive and negative real
contributions almost cancel. For even coordinates at that same scale
the signed sum is still large compared with the sum of absolute real
parts. These finite examples give no rate of cancellation, and the
three scales use different exponents.

## Inputs and coverage

Take $\inf I=R^3/2$, $\alpha=1/k$, $h=(\inf I)^{-1/k}$, $H=Rh$,
$B=U^2=R^2h$, $N=RB$, $|I|=N/2$ and $n_0=\inf I+N/4$.
Use $\tau=1/20$, which satisfies the required strict bound for all
three choices. The test $d>Q=B H^\tau$ is the integer comparison
$d^{20}>B^{20}H$.

| $R$ | $k$ | $h$ | blocks | minors | full labels | high labels | proper high | pairs | common factor |
|---:|---:|:---:|---:|---:|---:|---:|---:|---:|---:|
| 8 | 4 | 1/4 | 4 | 2 | 118 | 88 | 12 | 12 | 0 |
| 16 | 11 | 1/2 | 30 | 11 | 2,905 | 2,268 | 0 | 580 | 28 |
| 32 | 7 | 1/4 | 48 | 18 | 18,750 | 16,176 | 2,000 | 7,504 | 1,128 |

Counts are per parity. Full labels include the constant for each
minor. High labels have $d>Q$, proper high labels also have $d<D$.
The last column counts ordered pairs in the support with
$\gcd(d,d')>1$ for the **reduced** denominators. Across all parities
the two routes check 87,092 coefficients, each with and without the
center phase, and 32,384 ordered pairs with positive triangular weight.

Use every block $C=(a,b,u)$ with even diagonals $a,b$, odd $u$,
$\gcd(a,b,u)=1$ and
$$
 ((a-R)/H,(b-R)/H,u/U)\in[0,1/3]^2\times[-3/4,3/4].
$$
Take $\phi(X,Y)=(1+(X+2Y)^2)\rho(X)\rho(Y)$ with any smooth cutoff
$\rho$ equal to one for $|X|\le0.27$ and zero for $|X|\ge0.30$.
The script checks that no lattice sample lies in the transition.
Every nonzero weight is therefore $(B+(x+2y)^2)/B$. In each box
the minor span is at most $B<Q$ and $D<8N$. This ensures distinct
high labels and excludes nonzero overlaps within a single minor
without an asymptotic assumption.

## Two evaluations

1. For every $d\mid D=ab-u^2$ and reduced $j/d$, sum the weights
   against $e_d(j(bx^2/2-uxy+ay^2/2))$ over the specified parity
   and all blocks with that $D$. Divide by $D$ to get $A_D(j/d)$.
   Multiply by $e(n_0j/d)$ by shifting the numerator before evaluating
   the phase. Sort the high labels and enumerate circular gaps below
   $\Delta=1/(8N)$, pairing each product with its conjugate.
2. For every vector, enumerate $n\bmod D$ such that the determinant
   of the completed ternary matrix with last diagonal zero equals
   $2n\bmod D$. The last diagonal changes this determinant by a
   multiple of $D$. The unique residue increments a histogram $F_D(n)$.
   Compute the entire discrete transform
   $D^{-1}\sum_n F_D(n)e_D(-kn)$, then reduce $k/D$. Compare this
   table and its centered version coefficient by coefficient with
   the first route. Put $b_l=A_D(\theta_l)e(n_0\theta_l)$ and integrate
   the step function on the circle. The signed sum is
   $$
    \Delta^{-1}\int_{\mathbb R/\mathbb Z}
       \left|\sum_l b_l\,1_{[\theta_l,\theta_l+\Delta)}(t)\right|^2dt
       -\sum_l|b_l|^2 .
   $$
   Each overlap has length $\Delta t_{ll'}$. This computation uses
   endpoint events only, with the cut inside one arc to force a wrap.
   It never enumerates pairs.

## Rounding certificate

The circle is divided into $L=\operatorname{lcm}(16N,D_1,\ldots,D_s)$
units. Every endpoint, gap and overlap length is integral in these
units. Both routes use the same deterministic approximations to
roots of unity, and compare integer numerators exactly.

To bound the difference from the analytic values, put $S=10^{30}$.
The alternating arctangent series in Machin's formula encloses $\pi$
between two rationals spaced $10^{-40}$ apart. For $0\le x<7$,
the degree-96 Taylor remainder of $\exp(ix)$ has magnitude at most
$7^{97}/97!<1/S$. Computing successive positive terms in units of
$1/S$ with a floor at each step incurs error at most $e^7<3^7$
units per term by iterating the recurrence. Including the angular
error, the complex error per root is below $\epsilon=500000/S$.

For a high label belonging to $D$, let $M_l$ be the total weight at
$D$ divided by $D$. The coefficient error is at most $\epsilon M_l$.
Consequently the error in any reported sum is at most
$(2+\epsilon)\epsilon(\sum_l M_l)^2$, plus at most
$1/(LBS)^2$ per ordered pair for the integer square root used in the
absolute products. The script requires the resulting radius to be
below $10^{-12}$ and both rational endpoints to round to the displayed
eight decimals. This is a finite numerical check of the formulas. It
does not verify a uniform bound for (8).
