# Reconstructing Table 1 and the finite-prime calculation

## The sixteen binary forms

Sections 4 and 5 of the recognition paper reduce the large-prime calculation to two types with common first squared minimum $d$, where $3\le d\le95$ and $p\ge4096$. A reduced even binary block has diagonal entries $2a,2b$, off-diagonal entry $w$, and $d=4ab-w^2$, with $0\le w\le a\le b$ and $\gcd(a,b,w)=1$. Its least norm off the shortest axis is $e=(4pa+t^2)/d$, where $0\le t\le\lfloor d/2\rfloor$. Lemma 3.1 and the bound on $d$ force the two second minima to differ. The first primitive discrepancy is the smaller of the two values of $e$.

For $15a\le d$, the largest possible numerator of $15e-4p+59$, using only those bounds on $p,t$, is

$$
4\cdot4096(15a-d)+15\lfloor d/2\rfloor^2+59d.
$$

A block survives if $15a>d$ or this expression is strictly positive. Zero already suffices for the desired upper bound. Solving for $b$ from $d,a,w$ gives 120 reduced blocks, of which 99 are primitive and 16 survive. The remaining 83 have maximum numerator $-11180$.

For each surviving block $A$, the calculation enumerates the $d$ elements of $\mathbb Z^2/A\mathbb Z^2$. The class of $h=(v,u)^t$ gives the residue $r=-bv^2+wuv-au^2\bmod d$. Classes with $r$ a unit are grouped under all integral automorphisms of the block, including reflections. All minimizing directions of the projected binary form are used to compute $t$. Across the 16 blocks there are 347 classes, 206 with unit residue, and 71 orbits at 69 distinct pairs $(d,r)$. The two double entries occur in the same block, $(a,b,w)=(1,4,1)$. For $d=15,r=11$ the two values of $t$ are $1,4$, and for $r=14$ they are $2,7$. The other $d=15$ block contributes only $r=7,13$. The program compares every row, including multiplicities, with Table 1. [Table reconstruction](independent_table.py)

## Every pair in characteristics below 4096

**Completeness at each prime.** The independent calculation constructs 70,582 weighted four-vertex graphs. For each graph it deletes one row and the matching column of its Laplacian to obtain a positive definite even ternary matrix $M$ with $\det M=2p$. The even Clifford correspondence in Section 5 then gives an actual maximal order. Different graphs can give the same type. [Matrix generation](finite_forms.py)

The even lattice with Gram matrix $M$ has seven nonzero classes modulo twice the lattice. Its norm is $\sum w_{ij}(x_i-x_j)^2$, with the fourth coordinate fixed at zero. Within any parity class, partition the vertices by the parity of their coordinates and add the weights of the edges crossing the partition. This gives a lower bound on the norm, attained by the zero-one representative. The seven minima are recorded with their labels in $\mathbb F_2^3$, up to the 168 invertible linear changes of labels. Distinct such records certify distinct types. [Parity-class minima](finite_graph_types.py)

A separate calculation counts all types by Deuring's correspondence with Frobenius orbits of supersingular $j$-invariants. For $p>3$ it constructs the Hasse polynomial from the coefficient of $x^{p-1}$ in $(x^3+Ax+B)^{(p-1)/2}$, checks separability and counts its rational roots, treating $j=0,1728$ separately. All supersingular $j$-invariants are defined over $\mathbb F_{p^2}$, so the type number is half the sum of the geometric count and the $\mathbb F_p$ count. For $p=2,3$ there is one type. At **each of the 564 primes**, this total equals the number of distinct parity records. That equality proves coverage without assuming that the seven minima distinguish lattices in general. [Finite-field type counts](finite_type_counts.py) · [Deuring correspondence](https://arxiv.org/abs/2203.02097)

**First discrepancies.** For every order the verifier enumerates vectors of the Gross lattice with Gram matrix $\operatorname{adj}M$ by completing squares. It records the norms of primitive vectors up to sign through $B=\lfloor(4p+4)/15\rfloor$. Separately, for each signed coordinate triple it enumerates all integral scalar coordinates contributing to an order element of degree at most $\lceil B/4\rceil$, including scalar elements and imprimitive triples. Within each prime, the sorted primitive prefixes assign type IDs. Each ID has a witness matrix. [Vector and order-element enumeration](finite_signatures.py)

For each pair, $h$ is the first difference between the primitive norm lists. The first ordinary degree $m$ is found by splitting groups of equal order coefficients at successive degrees. All 3,114,181 unordered pairs among the 50,682 types separate within the ranges, and every pair satisfies $h\in\{4m-1,4m\}$. Only after this calculation does the audit compare all six entries of each submitted prime row and reconstruct the reference primitive prefixes at $p\ge5$. At $p=2,3$ the cutoffs give empty prefixes and there are no pairs. [Pair comparisons](finite_pairs.py) · [Reference-prefix comparison](finite_compare_reference.py)

| Result | Finite range |
|---|---|
| $p\equiv11\bmod15$, 71 primes | Unique maximizing Gross pair, $h=(4p+1)/15$ |
| $p\equiv14\bmod15$, 73 primes | Unique maximizing Gross pair, $h=(4p+4)/15$ |
| Maximizing pairs in those classes whose two minima are not both 15 | $p=11,29,41$, with minima $(3,4),(8,11),(11,12)$, respectively |
| Other classes with at least two types attaining $\lfloor(4p+4)/15\rfloor$ for the Gross maximum | $43$ |
| Other classes with at least two types attaining $\lfloor(p+4)/15\rfloor$ for the ordinary degree maximum | $17,19,23,31,37,43,53,67,79,127$ |
| Single-type primes | $2,3,5,7,13$, with degree maximum zero by convention |

For a small example one can inspect both coefficient lists at $p=59$. There are six types and fifteen pairs. The unique Gross maximizing pair first differs at norm 16. The ordinary degree counts at degrees 1 through 4 are $(2,0,0,6)$ and $(2,0,0,8)$.
