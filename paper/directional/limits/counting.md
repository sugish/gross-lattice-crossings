# How many pairs agree below one sixth?

These are two refinements of the [main argument](README.md). Neither is
needed for the limit theorem. Both proofs in this file are on paper.

## Counting unordered pairs

Let $N(p)$ count unordered pairs of distinct types with equal primitive
counts at every positive integer $n<p/6$. Equivalently, **both** first
excesses are at least $p/6$. Let $h(-96p)$ count proper primitive positive
form classes, as in Section 2 of the main argument. Then

$$
N(p)=\frac{h(-96p)}{16}+O(1)
$$

as $p$ tends to infinity through primes. In fact all but a bounded number of
the pairs are disjoint as pairs of types.

**Construction and multiplicity.** Among the $h(-96p)/8$ proper classes
with $\chi=23$, discard those of minimum at most 1000. The number discarded
is bounded independently of $p$ by reduction. Each remaining unoriented
class accounts for exactly two proper classes, since the isometry group
$\{\pm I\}$ contains no determinant $-1$ element. By Section 3 each gives
a pair counted by $N(p)$. Each endpoint recovers the plane as the integer
span of all vectors of norm below $p/6$, so distinct unoriented classes
give disjoint pairs.

There are exactly two completions up to isometry for each of these planes.
Indeed extend a fixed basis of the plane to a lattice basis and use
Section 1 with $k=6$. Write $H$ with entries $n,r,s$ and $n\equiv23\bmod24$.
If the last column above the diagonal is $(x,y)^t$, then
$y^2\equiv1\bmod24$ and $xy\equiv r\bmod12$. Thus
$y\equiv\pm1,\pm5\bmod12$, and $y$ determines $x$ modulo 12.
Changing the column by a multiple of 12 or an overall sign gives an
isometric completion by the basis change in Section 1. The two possibilities
are realized and inequivalent by Section 3.

**Converse.** Take one endpoint $X$ of a counted pair, with minimum $d$.
If $d\le1000$, then for all sufficiently large $p$ the other endpoint
has the same minimum. For any fixed $d$ the number of types is uniformly
bounded. In the notation of Section 4 there are only finitely many
$k,b,W$ satisfying $d=4kb-W^2$ with $|W|\le k\le b$. For each such
block the remaining column above the diagonal is determined up to a
change by the image of that block on $\mathbb Z^2$, a subgroup of
index $d$. Indeed adding a combination of the first two polar basis
vectors to the last effects this change, and the last diagonal entry
is then forced by the determinant. Thus small minima give $O(1)$ pairs.

For $d>1000$ take the two centered lifts of Section 4. All bounds below
are uniform because $27d^3\le256p^2$. In particular

$$
\frac{d+g}{p}\le\frac4{\sqrt{3d}}+\frac{5d}{4p}<\frac16
$$

for all sufficiently large $p$. The other endpoint represents $d,g$
primitively. For $k\le5$, Section 4 either gives an isometry or forces
a difference by $d+g$. For $k\ge7$, use
$W^2/(kd)\le k/d\le1/\sqrt{3d}$ to obtain

$$
\frac lp\le\frac17+\frac1{\sqrt{3d}}+\frac d{4p}<\frac16
$$

for all sufficiently large $p$, again impossible by three-norm rigidity.
Thus $k=6$. The common plane is saturated on both sides since the
saturation index squared divides 6. Its minimum is $d$. Its determinant
is $24p$, and the lower bound $p/6$ off this plane follows from the
squared height $\det G/\det H$. The two basis vectors of norms $d,g$
show that the plane is recovered from the short vectors.

The binary form is primitive. No odd prime can divide all its coefficients,
since its square would divide $24p$. If both diagonal entries were even,
both components of the last column above the diagonal in the polar
matrix would be even by $\operatorname{adj}H=12C-qq^t$. Together with
the last diagonal 12, expansion of the determinant would give $4\mid2p$.
Finally place a unit value modulo 24 first. Then $n=12C_{22}-y^2$,
where $C_{22}$ is even and $y$ is coprime to 6. Thus $n\equiv23\bmod24$.
This proves that the construction accounts for every remaining pair.

The [finite comparison](check_counts.py) tests the counts at primes below
4096. It makes no assumption about the size or periodicity of the bounded
remainder.

## A square-root improvement of the uniform lower bound

For all sufficiently large primes,

$$
B(p)\ \ge\ \frac p6+\frac{\sqrt{24p}}{1152}.
$$

For this refinement use the CM equidistribution theorem in the version for
**arbitrary** imaginary quadratic discriminants, due to Duke for fundamental
discriminants and extended by Clozel and Ullmo. See [Herrero, Menares and
Rivera-Letelier, Theorem 1](https://arxiv.org/pdf/2002.03232#page=2).
The conductor here is 2. The reduced class $[a,2b,c]$ corresponds to
$(-b+i\sqrt{24p})/a$ in the standard modular fundamental domain.
The normalized hyperbolic area above height 8 is $3/(8\pi)<1/8$;
the boundary has measure zero. Thus fewer than one eighth of all
proper classes lie at height at least 8 once $p$ is sufficiently large.
Exactly one eighth have $\chi=23$. At least one such class has
$a>\sqrt{24p}/8$. This counting argument uses equidistribution of all
classes, with no distribution hypothesis on an individual residue class.

For both completions in Section 3 any vector outside the plane costs at
least $p/6+a/144$. Substituting the lower bound for $a$ proves the claim.
This improvement is compatible with the lower limit of the ratio. It
gives no explicit starting prime.

### Using the slower direction

Taking the maximum over directions improves the constant to

$$
B(p)\ge p/6+25\sqrt{24p}/1152
$$

for all sufficiently large primes. For $j=1,5$ choose $u_j=12v_j-q_j$
minimizing $H(u_j)$ in this coset. Recall that $H$ denotes the binary
norm as well as its matrix in the marked basis. Each residue vector has
order 12 modulo 12, and $u_5\equiv5u_1\bmod12$.

If the vectors are independent, the absolute determinant of the pair
is a positive multiple of 12. The area inequality then gives
$\max H(u_j)\ge12\sqrt{24p}$. Otherwise write $u_j=m_j u$ for a common
primitive vector $u$. Both $m_j$ are units modulo 12 and
$m_5\equiv5m_1\bmod12$. At least one has absolute value at least 5.
Consequently $\max H(u_j)\ge25a$ in this case. In either case the
larger norm is at least $25\sqrt{24p}/8$.

For the corresponding lattice this lower bound divided by 144 is the
extra cost above $p/6$ on the layers $z=\pm1$. The layers $|z|\ge2$
cost at least $2p/3$. Before that lattice has any off-plane vector its
primitive count cannot exceed the other lattice's count, because the
plane is common. This proves the stronger directional bound. No
optimality for this second term is claimed.
