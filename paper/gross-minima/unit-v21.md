# Unit residues of a primitive binary block

This guide covers the finite counts in (2) and (3) of [Section 3 of the prime cap](prime-cap-v20.md#3-unit-residues-in-a-rectangle).
The Lean namespace is `GrossCrossings.Directional.BlockUnit`. To check the
full chain, run `lake build GrossCrossings.Directional.BlockUnitCount GrossCrossings.Directional.BlockUnitTripleBound` from `lean/`.

## The statement used in the count

Write $C=\left(\begin{smallmatrix}a&u\\u&b\end{smallmatrix}\right)$,
$D=ab-u^2$ and $Q(x,y)=bx^2-2uxy+ay^2$. Lean uses integer entries,
a natural number $D$ and `IsCoprime (D:ℤ) z` for the assertion that $z$
is a unit modulo $D$. All representatives may have either sign.

[BlockUnit.lean](../../lean/GrossCrossings/Directional/BlockUnit.lean)
gives two entry points.

* `primitive_reduction` assumes $\gcd(|a|,|b|,|u|)=1$, even $a,b$ and odd
  $u$. It chooses one integral $e=(i,j)$ with $Q(e)$ a unit. For every
  positive divisor $d$ of $D$ the linear coordinate
  $f(x,y)=(bi-uj)x+(aj-ui)y$ is onto modulo $d$ and
  $\gcd(d,Q(x,y))=1$ exactly when $\gcd(d,f(x,y))=1$.
  For any integers $x,y,n$, an even final diagonal entry completing the
  matrix to determinant $2n$ exists exactly when
  $D\mid 2nQ(e)+f(x,y)^2$.
* `prime_reduction` starts with a completed matrix of determinant $2p$
  for a prime $p$, with the same parity conditions, $|u|<p$ and $D<p$.
  A common prime divisor of $a,b,u$ would divide $2p$. Odd $u$ excludes
  two, and $0<|u|<p$ excludes $p$. This supplies primitivity. Also
  $Q(x,y)\equiv-2p\bmod D$, so the observed column has a unit value of $f$.

## Following the proof

1. [BlockUnitCRT.lean](../../lean/GrossCrossings/Directional/BlockUnitCRT.lean)
   proves `exists_unit` under the weaker assumptions of primitivity and
   **any odd modulus**, including one. For each distinct prime divisor,
   choose an axis with nonzero value or use $(1,1)$ if both diagonal
   entries vanish modulo that prime. The latter value is then $-2u$
   modulo the prime. Two finite Chinese remainder constructions combine
   the choices. Avoiding each prime suffices at every prime power.
   This gives integer witnesses alongside the
   [earlier finite-ring construction](../../lean/GrossCrossings/Directional/ReturnUnit.lean).
2. [BlockUnitLinear.lean](../../lean/GrossCrossings/Directional/BlockUnitLinear.lean)
   uses the [integer Gram identity](../../lean/GrossCrossings/Directional/ReturnArithmetic.lean)
   $Q(e)Q(x,y)=f(x,y)^2+D(iy-jx)^2$. The unit test follows by reduction
   modulo $d\mid D$. Surjectivity follows from $f(e)=Q(e)$. Neither
   individual coefficient of $f$ needs to be invertible.
3. [BlockUnitSlice.lean](../../lean/GrossCrossings/Directional/BlockUnitSlice.lean)
   takes $g=\gcd(d,aj-ui)$. Theorems `exists_second_iff` and `second_iff`
   say that $d\mid f(x,y)$ has a solution in $y$ exactly when $g\mid x$,
   and the solutions then form one class modulo $d/g$ for $d>0$.
   Theorem `parity_residue` combines any prescribed parity with a class
   modulo an odd integer. Applied to $g$ and $d/g$, the two resulting
   periods are $2g$ and $2d/g$.
4. [BlockUnitInterval.lean](../../lean/GrossCrossings/Directional/BlockUnitInterval.lean)
   estimates the count in one residue class in $(l,r]$ by the interval
   length divided by the period, with absolute error at most one.
   [BlockUnitBox.lean](../../lean/GrossCrossings/Directional/BlockUnitBox.lean)
   sums the column errors even when the second residue varies with $x$.
   [BlockUnitKernel.lean](../../lean/GrossCrossings/Directional/BlockUnitKernel.lean)
   applies these bounds to the two periods above. For a half-open
   rectangle of side lengths $X,Y$, the count satisfying $d\mid f(x,y)$
   and the prescribed parities differs from $XY/(4d)$ by at most
   $(X+Y)/2+1$, also when the periods exceed both side lengths.
5. [BlockUnitMobius.lean](../../lean/GrossCrossings/Directional/BlockUnitMobius.lean)
   expands the indicator of a unit as a sum over divisors. It obtains
   $\sum_{d\mid D}\mu(d)/d=\varphi(D)/D$ by inverting the divisor
   sum of the totient.
   [BlockUnitCount.lean](../../lean/GrossCrossings/Directional/BlockUnitCount.lean)
   combines the two identities with the uniform rectangle estimate.

## The resulting error in (3)

For a primitive block of odd positive determinant $D$, fix any parity
of the two entries. Let $S=(l,r]\times(s,t]$ with $l\le r$, $s\le t$,
$(r-l+t-s)/2\le B$ and $U\ge1$. The theorem `scaled_unit_count_error`
gives the explicit bound
$$
 \left|\#\{v\in US\cap\mathbb Z^2:
   v\equiv\epsilon\pmod2,\ \gcd(Q(v),D)=1\}
  -\frac{U^2|S|}{4}\frac{\varphi(D)}{D}\right|
 \le (B+1)U\tau(D).
$$
Here $\tau(D)$ is the number of positive divisors.

## The finite content sieve in (2)

Consider half-open real intervals of lengths $X,Y,Z$ for $a,b,u$,
respectively, with $a,b$ even and $u$ odd. Take $M$ to be a positive
integer bounding $|u|$ throughout the third interval. Let $N$ count the
primitive triples and put
$$
 \delta_M=\frac18\sum_{\substack{1\le d\le M\\d\ {\rm odd}}}
 \frac{\mu(d)}{d^3}.
$$

* [BlockUnitTriple.lean](../../lean/GrossCrossings/Directional/BlockUnitTriple.lean)
  multiplies the three progression counts for an odd divisor $d$.
  The absolute error from $XYZ/(8d^3)$ is at most
  $(XY+XZ+YZ)/(4d^2)+(X+Y+Z)/(2d)+1$.
* [BlockUnitTripleSieve.lean](../../lean/GrossCrossings/Directional/BlockUnitTripleSieve.lean)
  proves the finite Möbius expansion. Every common divisor divides the
  odd, nonzero coordinate $u$, so the cutoff misses none.
* [BlockUnitTripleCount.lean](../../lean/GrossCrossings/Directional/BlockUnitTripleCount.lean)
  sums the individual discrepancies.
  [BlockUnitTripleBound.lean](../../lean/GrossCrossings/Directional/BlockUnitTripleBound.lean)
  bounds the reciprocal-square sum by two and uses the harmonic sum
  estimate. The theorem `primitive_box_error` gives
  $$
    |N-XYZ\delta_M|
    \le \frac{XY+XZ+YZ}{2}+\frac{X+Y+Z}{2}(1+\log M)+M.
  $$
  In `primitive_box_scaled`, if $X,Y\le H\le U$ and $Z\le U$, this becomes
  $3HU/2+3U(1+\log M)/2+M$.

Passing from $\delta_M$ to $1/(7\zeta(3))$ and applying the prime bound
of Section 4 remain outside these finite arguments.
