# Primitive representation counts of Gross lattices cross at linear norm

How far must one count before each of two lattices represents some integer more often than the other? For the ternary Gross lattices of distinct maximal order types in the quaternion algebra ramified at a prime $p$ and infinity, this preprint gives the cutoff **$1369p$**. The count at each integer uses primitive vectors only. Either lattice can win first.

[Read the paper (PDF)](paper/gross-lattice-crossings.pdf) · [Examples and reproduction instructions](examples) · [Version 1.0.0 and source archive](https://github.com/sugish/gross-lattice-crossings/releases/tag/v1.0.0)

## The theorem

Let $a_L(n)$ count primitive vectors of squared length $n$ in a Gross lattice $L$, with both signs counted. For two different order types with lattices $L,L'$, there are $n_+, n_-\le 1369p$ such that

$$
a_L(n_+)>a_{L'}(n_+),\qquad a_L(n_-)<a_{L'}(n_-).
$$

Chevyrev and Galbraith asked for a bound $Cp$ with an absolute constant. Fung and Kane proved that both inequalities must eventually occur. A finite determination result of Schiemann, as used by Chevyrev and Galbraith, guarantees one discrepancy by $6p$. The new step in this manuscript forces the other sign on a comparable scale. Two explicit families have both first crossings at $4p/15+O(1)$, proving that the linear order of growth is sharp. The constant $1369$ is an explicit upper bound. [Chevyrev–Galbraith, §5](https://arxiv.org/html/1301.6875#S5) · [Fung–Kane, §3](https://arxiv.org/html/1511.02082#S3)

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

For citation, use *Primitive representation counts of Gross lattices cross at linear norm*, v1.0.0 (2026), and the versioned release. The paper describes the role of Rubinstein's guide and includes the references used in the argument.
