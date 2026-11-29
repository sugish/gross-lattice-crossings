# Primitive representation counts of Gross lattices cross at linear norm

How far must one count before each of two lattices represents some integer more often than the other? For the ternary Gross lattices of distinct maximal order types in the quaternion algebra ramified at a prime $p$ and infinity, this preprint gives the cutoff **$1369p$**. The count at each integer uses primitive vectors only. Either lattice can win first.

[Paper (PDF)](paper/gross-lattice-crossings.pdf) · [Lean proofs and build instructions](lean) · [Examples](examples) · [Version 1.1.0](https://github.com/sugish/gross-lattice-crossings/releases/tag/v1.1.0)

## The first crossings, verified in Lean

At $p=59$, two maximal orders have Gross lattices of minimum 15. Their counts agree through 15. At 16 the first lattice has two more vectors, and at 19 the second lattice has two more. The same first crossings hold when counting only primitive vectors.

Proposition 6.1 gives exact formulas for every prime $p\ge59$ in two residue classes. Write $\Delta(n)$ for the first lattice's count minus the second's. Both ordinary and primitive counts satisfy the table.

| $p\bmod 15$ | First $n$ with $\Delta(n)>0$ | First $n$ with $\Delta(n)<0$ |
|---|---|---|
| 14 | $(4p+4)/15$ | $(4p+49)/15$ |
| 11 | $(4p+1)/15$ | $(4p+16)/15$ |

The differences at these indices are $+2$ and $-2$. Before the first positive index every difference is nonpositive, and before the first negative index every difference is nonnegative. Lean proves this first for the explicit quadratic forms and then for the Gross lattices of nonconjugate maximal orders in the same rational quaternion algebra. Its completions are division algebras at $p$ and infinity and split at every other prime. Each progression gives arbitrarily large primes for which the counts agree at every $n<4p/15$. [Quadratic forms](lean/GrossCrossings/Family.lean) · [Maximal orders](lean/GrossCrossings/Proposition61.lean) · [Local classification](lean/GrossCrossings/LocalClassification.lean) · [Linear lower bound](lean/GrossCrossings/LinearLowerBound.lean)

## The amplification step, verified in Lean

Lemma 5.2 explains how one ordinary representation-count difference produces many. Suppose $p>100$ is prime and the two Gross lattices represent the same positive $d$ with $d^4\le p$, with the order-basis and discriminant hypotheses in the formal statement. If $r_L(n_0)>r_{L'}(n_0)$ for some $n_0\le6p$, then

$$
\#\{1\le n\le 7p : r_L(n)>r_{L'}(n)\}>\tfrac12\sqrt{p/d}.
$$

The proof identifies a common absolute inner product across the two lattices at the starting norm. Each contributing coset has a unique representative with the specified inner product. Opposite inner products contribute twice when nonzero and once at zero. Counting the distinct norms obtained from these representatives gives the strict inequality. [Intrinsic statement for subrings](lean/GrossCrossings/OrderSubring.lean) · [Common absolute inner product](lean/GrossCrossings/Lemma52.lean) · [Coset representatives and sign counts](lean/GrossCrossings/Lines.lean)

## The general upper bound

Let $a_L(n)$ count primitive vectors of squared length $n$ in a Gross lattice $L$, with both signs counted. For two different order types with lattices $L,L'$, there are $n_+, n_-\le 1369p$ such that

$$
a_L(n_+)>a_{L'}(n_+),\qquad a_L(n_-)<a_{L'}(n_-).
$$

Chevyrev and Galbraith asked for a bound $Cp$ with an absolute constant. Fung and Kane proved that both inequalities must eventually occur. A finite determination result of Schiemann, as used by Chevyrev and Galbraith, guarantees one discrepancy by $6p$. The new step in this manuscript forces the other sign on a comparable scale. Two explicit families have both first crossings at $4p/15+O(1)$, proving that the linear order of growth is sharp. The constant $1369$ is an explicit upper bound. [Chevyrev–Galbraith, §5](https://arxiv.org/html/1301.6875#S5) · [Fung–Kane, §3](https://arxiv.org/html/1511.02082#S3)

The full $1369p$ upper bound (Theorem 5.3) is proved in the paper. Its analytic estimates, including the spherical averages and Poisson summation argument, remain outside the current Lean development.

## How the proof works

- An elementary lattice-index computation shows that each squared area spanned by two independent Gross vectors is a positive multiple of $4p$. This constrains both the primal and the dual lattice. [Geometry](paper/geometry.tex)
- A radial average has positive weights, finite support and a Fourier transform with prescribed zeros. A first construction gives $O(p\log(2p))$ for every pair. [Logarithmic bound](paper/baseline.tex)
- For the linear bound, two spherical averages eliminate a shortest dual line in each lattice and sixteen more bound the remaining terms. If the two lattices share a small minimum, a congruence modulo $p$ turns one coefficient discrepancy into many of the same sign. [Linear bound](paper/linear.tex)
- For each prime $p\ge59$ congruent to 14 or 11 modulo 15, explicit orders give both first indices exactly. A separate construction from complex multiplication by the order of discriminant $-23$ gives equal counts for all $n<4p/23$ at every inert prime $p>23$. [Exact crossing formulas](paper/family.tex) · [CM construction](paper/sharp.tex)

## Check the examples

With Python 3.9 or newer, from the repository root:

```sh
python examples/crossings.py --check
```

The table covers all 40 unordered pairs at $p=11,23,59,71$. For example, at $p=59$ types 5 and 6 both have minimum 15. The first left-hand win is at 16 and the first right-hand win is at 19. [Input forms](examples/orders.json) · [Crossing table](examples/crossings.csv)

To rebuild the PDF with Tectonic from the repository root:

```sh
cd paper
tectonic gross-lattice-crossings.tex
```

## Review and citation

This is a public, AI-assisted research preprint maintained by the GitHub account `sugish`. Proof development, computational checks and automated review used OpenAI Codex. External expert review is open. For a correction, please give the section or equation, the specific inference at issue, and an example if applicable. [Open an issue](https://github.com/sugish/gross-lattice-crossings/issues)

For citation, use *Primitive representation counts of Gross lattices cross at linear norm*, v1.1.0 (2026), and the versioned release. The paper describes the role of Rubinstein's guide and includes the references used in the argument.
