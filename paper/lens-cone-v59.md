# A two-radius extension for the lens-space obstruction

This note connects the Lean quotient model to the extension used in
[v48, §2](lens-axial-v48.md). It treats the equal-dimensional case.

## What Lean proves

In the namespace `GrossCrossings.Directional.LensCone59`,
[the section theorem](../lean/GrossCrossings/Directional/LensConeSection59.lean) has type

```lean
theorem of_section {p n K : ℕ} [NeZero p]
    (h : LensSection36.HasSection p n K) : Extended p n K
```

No primality, parity or dimension inequality is required here. Write $S_n$
for the unit sphere of $\mathbb C^n$ and $L=S_n/\mu_p$.
[The input](../lean/GrossCrossings/Directional/LensSection36.lean) is a
continuous nowhere-zero section over $L\times L$ with fiber action
$(a,b)v=a^{-1}bv$. Lifting, normalizing and
[conjugating the first sphere variable](../lean/GrossCrossings/Directional/LensPlanner52.lean)
give a continuous $F:S_n\times S_n\to S_K$ satisfying
$F(ax,by)=abF(x,y)$ for $a,b\in\mu_p$. The corner data below refer to this
transformed map.

For $z=(r,s,x,y)\in[0,1]^2\times S_n\times S_n$,
[the relation](../lean/GrossCrossings/Directional/LensConeModel59.lean)
`Move p z z' a b` means $z'=(r,s,ax,by)$ with $a,b\in\mathbb C$ of norm
one, $r=0$ or $a\in\mu_p$, and $s=0$ or $b\in\mu_p$.
`Disk p n` quotients by these moves. `Total p n K` also replaces
$v\in\mathbb C^K$ by $abv$ in the same move. The
[continuous projection and size](../lean/GrossCrossings/Directional/LensConeFiber59.lean)
send $[z,v]$ to $[z]$ and $\|v\|$, respectively.

The [cone](../lean/GrossCrossings/Directional/LensConeBase59.lean)
$C(z)=rsF(x,y)$ has [norm](../lean/GrossCrossings/Directional/LensConeNorm59.lean)
$rs$ and vanishes exactly on the two zero axes. These norm statements
require only a sphere-valued $F$. [Equivariance under moves](../lean/GrossCrossings/Directional/LensConeMove59.lean)
uses the displayed $\mu_p$-action off the axes and vanishing on them.
Thus `Extended` is witnessed by the continuous right inverse
$[z]\mapsto[z,C(z)]$ of the projection, of size $rs$, with value
$[z,F(x,y)]$ at $r=s=1$.

## Detecting points and the nonzero set

At radius zero the tensor powers alone lose the underlying projective point.
The [projector coordinates](../lean/GrossCrossings/Directional/LensConeProject59.lean)
retain both lines. Equality of projectors gives a [unit scalar](../lean/GrossCrossings/Directional/LensConePhase59.lean).
At positive radius a nonzero coordinate raised to the power $p$ shows that
the scalar is a [root of unity](../lean/GrossCrossings/Directional/LensConeRoot59.lean).
Together with the radii, the projectors and tensor powers therefore
[separate points](../lean/GrossCrossings/Directional/LensConeSeparate59.lean).
The coordinate map is a [closed embedding](../lean/GrossCrossings/Directional/LensConeEmbed59.lean).
Its [image](../lean/GrossCrossings/Directional/LensConeImage59.lean)
consists exactly of the pairs of projectors and radial tensors
$\eta x^{\otimes p},\zeta y^{\otimes p}$, with the two radii
$|\eta|,|\zeta|\le1$. Every such pair is realized by
[choosing phases pointwise](../lean/GrossCrossings/Directional/LensConeSurj59.lean).
This argument needs no continuous choice of a $p$th root.

The [open subsets](../lean/GrossCrossings/Directional/LensConeOpen59.lean)
$U=\{r>0\}$ and $V=\{s>0\}$ intersect in precisely the nonzero set
of the extension. Their union omits the locus $r=s=0$.
[The corner map](../lean/GrossCrossings/Directional/LensConeBoundary59.lean)
is defined on the product of the two actual lens quotients.
[extend_section](../lean/GrossCrossings/Directional/LensConeTransfer59.lean)
proves the projection identity, positivity criterion and unit norm along
that map for one and the same continuous section.

## Geometric interpretation and limits

For $n\ge1$, take the two tautological lines on
$M=\mathbb CP^{n-1}\times\mathbb CP^{n-1}$. Over $([x],[y])$, the
[disk coordinates](../lean/GrossCrossings/Directional/LensConeDisk59.lean)
are those of $(r x^{\otimes p},s y^{\otimes p})$.
The [fiber coordinates](../lean/GrossCrossings/Directional/LensConeTensor59.lean)
are those of $\overline{v_j}\,x\otimes y$ for each $j$. This is
**conjugate-linear in $v$**. Invariance follows from
$\overline{ab}\,ab=1$.

In the notation of v48, $E=D_1\times_M D_2$ and the corner
$B=F_1\cap F_2=S_1\times_M S_2$ has $r=s=1$. The full boundary
$\partial E=F_1\cup F_2$ has $\max(r,s)=1$ and contains $(r,s)=(1,0)$,
where the extension vanishes. Thus `cone_boundary` concerns the corner.
The relative Thom pullback in v48 lies in $H^{2K}(E,B;\mathbb Z)$.
The identification of the quotients with the actual disk and vector
bundles, the corner with the sphere-bundle product, and the Thom-class
argument remain outside this Lean proof. In particular, the conjugation
above must be accounted for before choosing the complex orientation.

## Reproduction

In the repository's `lean/` directory, run

~~~sh
lake build GrossCrossings.Directional.LensAudit55
~~~

The [audit](../lean/GrossCrossings/Directional/LensAudit55.lean) checks
the dependencies of the theorem declarations in the extension modules.
The implication from a section on the pair to a passing class in the
[polynomial quotient](lens-results-v58.md) remains a hypothesis of
`section_class`.

## Precedents

The two-radius formula already occurs for real projective spaces in
[Farber–Tabachnikov–Yuzvinsky, §5, proof of Lemma 10](https://arxiv.org/pdf/math/0210018#page=9)
and [González–Grant–Torres-Giese–Xicoténcatl, §2.2, (11)](https://arxiv.org/pdf/1206.0271#page=8).
For the relative Euler class via extension and Thom pullback see
[Crabb, §1](https://arxiv.org/pdf/2305.12836#page=2).
We make no novelty claim for the radial construction.
