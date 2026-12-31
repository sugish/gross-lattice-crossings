# Six motion-planning domains in dimensions three and five

For the scalar action of the cube roots of unity we obtain

$$
\operatorname{TC}(L_3^3)=\operatorname{TC}(L_3^5)=5.
$$

We use reduced topological complexity. Both spaces require exactly six
open domains. This gives a negative answer to the strict-increase question
in [Minowa, Problem 7.2](https://arxiv.org/pdf/2612.15373#page=19)
at $p=3$, $m=2$. This proof treats that single pair.

**Follow-up.** See [flat intervals and unbounded jumps](lens-jumps-v31.md)
for all odd primes and [the verification guide](lens-checks-v31.md)
for the distinction between the fully formal first interval and the
geometric input still required for the jump theorem.

[Final Lean statement](../lean/GrossCrossings/Directional/LensMinowa30.lean)
· [Axiom audit](../lean/GrossCrossings/Directional/LensAudit30.lean)
· [Replay](#replay)

## Conventions and scope

[The space](../lean/GrossCrossings/Directional/LensSphere30.lean) `L n`
is the orbit space of the unit sphere in $\mathbb C^n$ under scalar
multiplication by the cube roots of unity. Thus the real dimension is
$2n-1$. [The definition of TC](../lean/GrossCrossings/Directional/LensTC30.lean)
takes the infimum of $k$ such that $X^2$ is covered by $k+1$ open sets
with continuous families of paths joining the two coordinates.
`planner_iff_exists_section` verifies the equivalent definition using
sections of the endpoint map on the compact-open path space.
`tc_le_iff` recovers a cover from any finite upper bound.

In `GrossCrossings.Directional.LensMinowa30` the two public conclusions are

```lean
theorem plateau :
    tc (L 2) = 5 ∧ tc (L 3) = 5

theorem counterexample :
    ¬ (∀ m : ℕ, 1 ≤ m → tc (L m) < tc (L (m + 1)))
```

The witness is a positive index, so no convention for dimension $-1$ is
needed. The proof uses Lean and mathlib. All references below are for
comparison. No lens-space computation is imported as an axiom.

## Six domains suffice

Let $\omega$ be a primitive cube root of unity and $e=(1,0,0)$.
For a unit vector $x$ in $\mathbb C^3$, use the bilinear cross product
and set

$$
F_x(v)=x\times v+\left(\sum_j\bar x_j v_j\right)\bar x.
$$

[Direct expansion](../lean/GrossCrossings/Directional/LensCross30.lean)
gives $F_{-\bar x}F_x=I$ and $F_{a x}=aF_x$ for $a^3=1$. The second
identity uses $\bar a^2=a$. Consequently

$$
B(x,y)=\omega F_{-\bar x}F_{-y}e
$$

never vanishes, transforms by $a^{-1}b$ under $(x,y)\mapsto(ax,by)$,
and satisfies $B(x,-x)=\omega e$.

Use [two open subsets of the complex plane](../lean/GrossCrossings/Directional/LensCharts30.lean).
In $U_0$ the real part of a nonzero point strictly exceeds the real
parts of its two other translates. Put
$U_1=\{z: iz\in U_0,\ z^3\ne1\}$. Each set contains at most one point
of each orbit. Every nonzero orbit meets at least one set. Indeed, a tie
for the largest real part forces the cube to be real, and multiplication
by $i$ resolves this tie. The roots of unity are handled by $1\in U_0$.
Neither set contains $\omega$ or $0$.

For each of three coordinates $j$ and each of two sets $U_i$, take the
image of $\{(x,y): B_j(x,y)\in U_i\}$ under the pair of orbit projections.
These six open sets cover the product. On each, any two allowed lifts of
one pair differ by a simultaneous rotation. The value at $(x,-x)$ rules
out antipodes. Hence the normalized segment from $x$ to $y$ stays defined
and projects to a well-defined path. [Descent along an open quotient](../lean/GrossCrossings/Directional/LensGluing30.lean)
also proves continuity with the time parameter. For the three-sphere,
pad the vectors by zero to **select** lifts and take the segment in the
original sphere. See [`six_of_map`](../lean/GrossCrossings/Directional/LensUpper30.lean).

## Five domains are impossible

The numerical lower bound agrees with
[Farber–Grant, Theorem 11](https://arxiv.org/pdf/0706.2497#page=7)
at $k=\ell=1$, with their count of domains. We give a direct proof on
ordered lists of nearby points.

1. **Lift the paths.** Pull back a proposed five-domain cover to
   $X=S^3\times S^3$ by the identity or the zero-padding map on both
   factors followed by the quotient. Write $g,h$ for multiplication
   by $\omega$ on the first and second factors. Path lifting gives a
   locally constant relative rotation over each domain. With the sign
   convention of [the label construction](../lean/GrossCrossings/Directional/LensMotionColorLift30.lean),
   the label in $\mathbb F_3$ increases by $1$ under $g$ and decreases
   by $1$ under $h$. By compactness one can choose an invariant color
   from the five domains at each point and an $\varepsilon>0$ so that
   points of the same color at distance less than $\varepsilon$ have
   the same chosen label.

2. **Force vanishing by counting colors.** Let $\ell$ select the label
   at the first occurrence of the least color on a nonempty ordered list.
   Use the alternating deletion coboundary $\delta$. For an invariant
   cocycle $b$, write $q(t)=t(t-1)/2$, $r(t)=t(t+1)/2$ and form

$$
U=\ell b,\quad V=q(\ell)b,\quad O(b)=\delta U,\quad
W=\ell\delta V-r(\ell)O(b),\quad E(b)=\delta W.
$$

   For a shift by $a=\pm1$, the changes in $U,W$ are $ab$ and
   $a\delta V+q(a)O(b)$. Thus $O(b),E(b)$ are invariant cocycles.
   Summing over three translates gives $NU=0$, $NW=O(b)$.
   See [the identities](../lean/GrossCrossings/Directional/LensFlag30.lean).
   On lists of diameter less than $\varepsilon$, applying
   $\delta(f(\ell)b)$ to a cocycle supported on lists with at least
   $k$ colors raises the minimum to $k+1$. On a list with just $k$
   colors all potentially contributing faces retain the same colors,
   hence the same selected label, so the sum is a multiple of $\delta b$.
   Each term of $E$ applies this argument twice. Starting with the
   constant degree-zero cochain $1$, [the support argument](../lean/GrossCrossings/Directional/LensSupport30.lean)
   forces $O(E(E(1)))$ to vanish on every small six-entry list.

3. **Evaluate on a small chain.** For $0\le i\le3$ and $j=\lfloor i/2\rfloor$
   take $D_i\subset S^3$ with coordinates after $j$ zero (indexing from
   zero), $\Re(\omega z_j)\le0$, and, for even $i$, also
   $\Re(\omega^2 z_j)\le0$. These [contractible sets](../lean/GrossCrossings/Directional/LensCells30.lean)
   contain the preceding set and its required translates. On the twelve
   products $D_i\times D_j$ with $0\le i\le3$, $0\le j\le2$, construct
   chains $A_{ij}$ supported on small lists of length $i+j+1$.
   They act as linear functionals on cochains. Start at one point and use

$$
\partial A_{ij}=T_i(g)A_{i-1,j}+(-1)^i T_j(h)A_{i,j-1}
$$

   in positive total degree, omitting a term of index zero, with
   $T_{\rm odd}(g)=g-1$ and $T_{\rm even}(g)=1+g+g^2$ for positive
   indices. The [boundary cancellation](../lean/GrossCrossings/Directional/LensGridBoundary30.lean)
   includes the augmentation in degree one. [Filling](../lean/GrossCrossings/Directional/LensFill30.lean)
   by discretized contractions and a prism identity allows the
   [whole rectangle](../lean/GrossCrossings/Directional/LensGrid30.lean)
   to be made at the required scale.

The [evaluation](../lean/GrossCrossings/Directional/LensEvaluation30.lean)
now gives, in $\mathbb F_3$,

$$
\begin{aligned}
 A_{32}(O(E^2(1))) &= A_{22}(E^2(1))\\
 &= A_{12}(O(E(1)))+A_{21}(O(E(1)))\\
 &= A_{02}(E(1))-A_{20}(E(1))\\
 &= -1-1=1.
\end{aligned}
$$

This contradicts vanishing. [The obstruction](../lean/GrossCrossings/Directional/LensObstruction30.lean)
applies to both spaces without a retraction from the larger one.

## Relation to earlier work

[González–Velasco–Wilson, last part of Appendix A](https://arxiv.org/pdf/1111.4669#page=30)
discuss a gap in an earlier nonexistence argument for same-dimensional
axial maps. The repair there treats even orders. Here the explicit value
of $B$ on antipodal pairs is what permits direct path planning for order
three. The formal conclusion concerns ordinary TC. It makes no assertion
about the classification of axial maps, arbitrary primes, or priority.

## Replay

Use the toolchain and mathlib revision pinned in `lean/`. From a fresh
checkout in Bash, run

```bash
cd lean
mapfile -t modules < <(awk '$1 == "import" && $2 ~ /^Mathlib\./ {print $2}' GrossCrossings/Directional/Lens*30.lean | sort -u)
lake exe cache get "${modules[@]}"
lake build GrossCrossings.Directional.LensAudit30
lake env lean -DwarningAsError=true GrossCrossings/Directional/LensAudit30.lean
```

The audit rejects new axioms in the 26 proof modules and checks the
transitive dependencies of every theorem declaration in them, including
compiler-generated ones. The local replay checked 341 declarations.
For both `plateau` and `counterexample` the reported dependencies are
`propext`, `Classical.choice` and `Quot.sound`. To replay the proof
modules in the Lean kernel after the build, use

```bash
lake env leanchecker -v GrossCrossings.Directional.LensMinowa30
```

The last command selects the endpoint module. To replay the entire
family in a checkout with only this target built, replace the last
argument by `GrossCrossings.Directional`.
