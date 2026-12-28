# Checking the nonzero shifts in (G)

[The script](check_shift_v22.py) checks the normalization, both signs of the
integer gaps and the subtraction of the zero shift in
[the gap covariance criterion](gap-covariance-v21.md#1-one-condition).
It uses the actual Fourier coefficients for three finite boxes. These
examples give no power saving in (G) and no estimate for primes.

## Reproduction

From the repository root run

~~~
python -B -I paper/gross-minima/check_shift_v22.py
~~~

Only the Python standard library is needed. The script checks every
ordered tuple in the indicated boxes. The first and last rows use
$\beta=4/7$ and $\beta=6/7$ respectively.

| $R$ | $\beta$ | $J$ | $\mathcal C_I$ | $\mathcal D_0$ | $\mathcal V_J$ | Part of $\mathcal V_J$ with $g<0<g+r$ |
|---:|---:|---:|---:|---:|---:|---:|
| 16 | 4/7 | 8 | 0.20840831 | 8.52704252 | 5.82290858 | 2.83537101 |
| 16 | 5/7 | 22 | 0.23723198 | 10.92348845 | 9.73376305 | 4.53896830 |
| 32 | 6/7 | 211 | 0.06779518 | 5.13703716 | 8.56037869 | 4.11752146 |

In the last row, 1,404 of the 3,908 contributing numerator pairs use at
least one proper denominator. The two denominators have a common factor
in 712 pairs. There are 72 fibres with more than one pair, so grouping
before squaring matters. The positive shifts include 56,450 crossings
of zero out of 111,258 ordered gap comparisons.

## Fixed finite input

Take $\beta=p/7$ for $p=4,5,6$, $h=(R^3/2)^{-p/21}$,
$H=Rh$, $U=R\sqrt h$, $N=R^3h$ and $X=R/h$.
Use $n_0=R^3/2+\lfloor N/4\rfloor$,
$\tau=1/20$ and $\varepsilon=1/7$.
For $A=(R^3/2)^p$ the cutoff $d>U^2H^\tau$ is exactly
$d^{20}A>R^{41}$. Also $J=\lceil (A/R^6)^{1/7}\rceil$.
Integer powers decide all cutoffs, including
$(8R^3|g|)^{21}<(de)^{21}A$ for the open gap interval.

Use every primitive block with even diagonals in $[R,R+H]$ and
odd off-diagonal in $[-U/2,U/2]$. Take $v=(x,y)$ of parity $(0,1)$
and a nonnegative smooth test equal to one on $[-0.47,0.47]^2$,
supported in $(-0.49,0.49)^2$. The script checks $3<0.47U$ and
$0.49U<4$, so all such tests give the same twelve samples in each box.

## Independent evaluations

1. Evaluate the centered reduced coefficients by the binary half norm
   $q_C(v)=v^t(\operatorname{adj}C)v/2$ with phase
   $e_d(j(n_0+q_C(v)))$. Enumerate the two unit numerators directly,
   then center $ej-dj'$ modulo $de$.
2. For each block and vector, enumerate $n\bmod D$ satisfying
   $2n\equiv\det\left(\begin{smallmatrix}C&v\\v^t&0\end{smallmatrix}\right)
   \pmod D$. The full grid transform of the resulting histogram must
   reproduce the reduced coefficients at index $jD/d$. Independently,
   start at each signed gap $g$, put $a=(d,e)$ and solve
   $(e/a)j=g/a\bmod d/a$ when $a\mid g$. Lift through all $a$ residues,
   recover $j'=(ej-g)/d\bmod e$ and impose both unit conditions.
   The two lists of numerator pairs must agree exactly. For each gap the
   product of the two coefficients is also recomputed using the single
   phase $e_{de}(n_0g-ejn+dj'n')$ on the two histograms.

For $b=(D,E,d,e)$ let $P_b(g)$ denote the sum of centered products
including the factor $1-8N|g|/(de)$. Thus $Z_b(g)=R^2P_b(g)/(m_E a^{1/4})$.
The code checks $\sum_{b,g}P_b(g)=\mathcal C_I$ against a direct dot
product on the histogram transforms. Each quadratic expression in
$P_b$ has multiplier $R^4/(m_E^2\sqrt a)$. No division by $m_D$ occurs.

For each tuple, the code compares positive shifts $0<r<J$ with

$$
 \sum_{s=\min g-J}^{\max g-1}
 \left|\sum_{i=1}^J Z_b(s+i)\right|^2
 =
 J\sum_g|Z_b(g)|^2+
 2\sum_{g<g'<g+J}(J-g'+g)
       \Re(Z_b(g')\overline{Z_b(g)}).
$$

The equality is tested in integers before the common quadratic multiplier.
Values outside the support, including the gap zero, vanish. The first
term is the shift diagonal. The second equals twice $J$ times the
tuple's contribution to $\mathcal V_J$. There is no circular wraparound.

In the output, __D0/scale__ divides $\mathcal D_0$ by $R^2h^2T^2=R^8h^7$.
__G__ is $\mathcal V_J/(J R^{9-10\beta})$, so (G) asks for a one-sided
power saving in this quantity. __G_local__ instead divides $\mathcal V_J/J$
by $R^4T^2h^4/X=R^9 h^{10}=2^{10\beta/3} R^{9-10\beta}$.

## Rounding and expected output

Put $S=10^{32}$. The script brackets $\pi$ by adjacent multiples of
$10^{-40}$ using the alternating Machin series. The degree-90 Taylor
polynomial of the complex exponential at angles of magnitude at most
$\pi$ has remainder bounded by $4^{91}/91!<1/S$. Horner evaluation
floors each coordinate at resolution $1/S$, with accumulated error
at most $2\exp(4)/S$. Reflection uses exact conjugation. Including
the angle error gives a root error below $200/S$.
In the joint phase check the two-root product and the single root
therefore differ by at most $600/S+(200/S)^2$ per term.

Rounding $N$ down at resolution $1/S$ changes each triangular weight
by at most $8/S$. Put $u=(1+200/S)^2(1+8/S)-1$. For a tuple with
$n_b$ contributing numerator pairs put $B_b=12^2 n_b m_Dm_E/(DE)$.
Then the total absolute error of its $P_b$ sequence is at most $uB_b$
and its exact absolute mass is at most $B_b$. The quadratic error
for each reported shift statistic is at most

$$
 ((1+u)^2(1+1/S)-1)
   \sum_b (R^2B_b/m_E)^2,
$$

including rounding $1/\sqrt a$ down at resolution $1/S$. This follows
by the product inequality with all shift weights bounded by one.
The code checks that both the linear and quadratic error budgets are
below $10^{-16}$. Each printed decimal is accepted only when the
rational interval endpoints, including bounds for the scale factors,
round to the same eight decimal places.

~~~
R=16 beta=4/7 n0=2287 J=8 blocks=14 minors=5
  tuples=38 active=32 pairs=268 proper=60 shared=20 multiple=8 shifts=848 crossings=252
  C=0.20840831 D0=8.52704252 V=5.82290858 Vcross=2.83537101
  D0/scale=0.00005164 G=0.00008047 G_local=0.00002149
R=16 beta=5/7 n0=2214 J=22 blocks=14 minors=5
  tuples=48 active=36 pairs=388 proper=108 shared=28 multiple=12 shifts=2556 crossings=1280
  C=0.23723198 D0=10.92348845 V=9.73376305 Vcross=4.53896830
  D0/scale=0.00084001 G=0.00256824 G_local=0.00049306
R=32 beta=6/7 n0=16896 J=211 blocks=16 minors=6
  tuples=196 active=136 pairs=3908 proper=1404 shared=712 multiple=72 shifts=111258 crossings=56450
  C=0.06779518 D0=5.13703716 V=8.56037869 Vcross=4.11752146
  D0/scale=0.00125416 G=0.00918642 G_local=0.00126783
~~~
