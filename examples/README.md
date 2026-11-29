# Complete small-prime comparisons

The table covers every unordered pair of distinct maximal-order types in $B_{p,\infty}$ for $p=11,23,59,71$. A type is a conjugacy class of maximal orders. At each prime, order labels are the one-based row numbers in [orders.json](orders.json). All counts include both $x$ and $-x$.

Run this from the repository root with Python 3.9 or later.

```sh
python examples/crossings.py --check
```

The script uses the Python standard library. Omitting the flag prints the [CSV](crossings.csv). Its columns give the least positive and least negative index for each difference $r_{\rm left}(n)-r_{\rm right}(n)$, along with the signed count at that index. The second set of columns compares the primitive counts.

| $p$ | Types | Pairs | Example (left, right) | Common minimum | First positive | First negative |
|---:|---:|---:|---|---:|---:|---:|
| 11 | 2 | 1 | | | | |
| 23 | 3 | 3 | | | | |
| 59 | 6 | 15 | (5, 6) | 15 | $n=16$, difference $+2$ | $n=19$, difference $-2$ |
| 71 | 7 | 21 | (5, 6) | 15 | $n=19$, difference $+2$ | $n=20$, difference $-2$ |

Both equal-minimum examples have the same first crossings for ordinary and primitive counts. The two notions can differ: at $p=71$ for types 1 and 4 the first negative difference occurs at 24 for all vectors and at 12 for primitive vectors. At norm 12 the first lattice has the doubles of its norm-3 vectors.

The same command checks both signs and both counting conventions for the two explicit families in the paper. For $p=89,149,179$ it checks first indices $(4p+4)/15$ and $(4p+49)/15$. For $p=101,131,191$ it checks $(4p+1)/15$ and $(4p+16)/15$. In both families the signed differences at these indices are $+2$ and $-2$, respectively. These six checks use the full vector enumeration and do not assume the first-crossing formulas.

## Certificates for the orders

Each input $(a,b,c,u,v,w)$ specifies the integral ternary quadratic form
$$
q(X,Y,Z)=aX^2+bY^2+cZ^2+uYZ+vZX+wXY,\qquad
M=\begin{pmatrix}2a&w&v\\w&2b&u\\v&u&2c\end{pmatrix}.
$$
The positive leading principal minors certify positive definiteness. For every row,
$$
\det M=2(4abc+uvw-au^2-bv^2-cw^2)=2p.
$$
Its even Clifford order $\mathcal O=C^0(q)$ has reduced discriminant $p$. The rational quaternion algebra is definite because $q$ is positive definite. Its reduced discriminant divides $p$ and it must ramify at another place besides infinity, so its finite discriminant is $p$. The order is thus maximal. [Voight, *Quaternion Algebras*, Chapter 22, especially (22.1.2)](https://link.springer.com/chapter/10.1007/978-3-030-56694-4_22)

In the Clifford algebra take the cyclic products $i=e_2e_3,\ j=e_3e_1,\ k=e_1e_2$. Applying $\tau(z)=2z-\operatorname{trd}(z)$ to the basis $1,i,j,k$ shows that the Gross lattice has basis $\tau(i),\tau(j),\tau(k)$. The norm on a pure bivector is the determinant of the binary Gram matrix. Polarizing this identity in the indicated cyclic basis gives the norm of a Gross vector with integer coordinates $v$ as $v^{\mathsf T}Gv$ for $G=\operatorname{adj}(M)$. For example its first diagonal entry is $4bc-u^2$ and its $(1,2)$ entry is $uv-2cw$. This fixes all factors of two.

The class number of a maximal order in $B_{p,\infty}$, counting ideal classes, is $\lfloor p/12\rfloor+2$ for $p\equiv11\bmod12$. The type number is at most this, since every maximal-order type occurs as the left order of a right ideal of a fixed maximal order. At the four primes these upper bounds are $2,3,6,7$. The CSV exhibits a difference of representation counts for every pair in each list. Isomorphic orders give isometric Gross lattices, so the lists attain the bounds and are complete. [Class-number formula, equation (54)](https://research-portal.uu.nl/files/103734845/1_s2.0_S0001870821002516_main.pdf) · [Deuring correspondence and types](https://arxiv.org/abs/2203.02097)

## Exhaustiveness of the vector enumeration

For $v^{\mathsf T}Gv\le B$, Cauchy–Schwarz in the $G$-inner product gives
$$
 |v_i|^2\le B(G^{-1})_{ii}.
$$
Here $G^{-1}=M/(2p)$, so the three coordinate bounds are $\lfloor\sqrt{Ba/p}\rfloor,\lfloor\sqrt{Bb/p}\rfloor,\lfloor\sqrt{Bc/p}\rfloor$. The script uses integer square roots and tests all triples in the resulting box with $B=256$. A triple is primitive precisely when its coordinates have gcd one. A second check decomposes each ordinary count as $\sum_{k^2\mid n}r^{\rm prim}(n/k^2)$. Since both signs occur within the box for every pair, the reported first indices are exact.
