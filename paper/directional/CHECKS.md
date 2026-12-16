# Checking both directions of a first difference

For an ordered pair of distinct maximal-order types, take the first norm where the left Gross lattice has more primitive vectors than the right, counting both signs. Write $B(p)$ for the maximum over all ordered pairs and put $B(p)=0$ for a single type. This is a norm cutoff. The recognition paper studies a different first difference, measured in endomorphism degrees.

Run from the repository root with Python 3.10 or later. The checks use only the standard library.

~~~sh
python -B -O paper/directional/check_small.py
python -B -O paper/directional/rebuild.py
python -B -O paper/directional/check_short.py
~~~

[The Lean proof map](limits/matrix.md) covers the matrix upper bound for
$p\ge138240$ and the limit. The threshold $4096$ in this guide belongs
to the paper proof.

## All primes below 4096

[The table](by-prime.csv) records the number of types, the number of ordered pairs, $B$, the number of maximizing directions, one maximizing pair with its two first differences, the Legendre symbol $(p/23)$, the centered root $t$ for inert $p>7$, and the number of types of minimum 23. Empty witness fields denote a single type. IDs use the [recognition audit](../recognition/independent-audit/README.md). To regenerate the table, run the first command with the additional flag **--by-prime** and save standard output as CSV.

* [check_small.py](check_small.py) checks the SHA-256 of the recognition audit's type file and reads the six matrix entries for every type. It disregards the stored shell lists and pair comparisons. If $G=\operatorname{adj}(M)$ and $v^tGv\le C$, then $v_i^2\le C M_{ii}/(2p)$. The full box, a gcd test and one choice of sign give all primitive sign pairs up to $C=\min(p,\lfloor(8p+121)/23\rfloor)$. A repeated pair at a norm makes the check fail. Both directions must occur in the box for every pair of types.
* [rebuild.py](rebuild.py) starts again with the even matrices and class-number formula in [verify.py](../recognition/verify.py). For $p\ge5$ it regenerates the set of bit strings using that program's enumeration of witnesses and vectors. Each distinct string forces a distinct type. Reaching the type number proves completeness without assuming the search found every reduced matrix. The code compares the entire set with the first method, computes directed maxima and multiplicities afresh, and checks the two directions of each witness in the CSV. At 2 and 3 there is a single type. Both methods use the same underlying Clifford correspondence and type-number theory. The [earlier audit](../recognition/independent-audit/README.md) documents those inputs.

Expected totals are **564 primes, 50,682 types, 6,228,362 ordered pairs**. For each of the 281 primes $p>7$ that are nonsquares modulo 23 the checks give $23B=8p+t^2$. Of the 278 primes with square residue, only $p=29$ has $23B\ge8p$. The ramified prime gives $B(23)=8$. Exactly 48 primes attain the rounded bound, and 24 give $23B=8p+121$. For example $p=97$ gives first differences 39 and 19. Do not infer uniqueness for all small inert primes. The maximum is reached twice at 43 and three times at 53.

## Short axes, with no file of types

[check_short.py](check_short.py) is an independent check of the reduction at $p\ge4096$ for first minima $d<47$. For a reduced polar matrix $A$ of determinant $d$ it enumerates the kernel of $A$ modulo $d$ and uses $p\equiv-\lambda^t A\lambda/(2d)\pmod d$ for the linear term of a lift. This avoids relying on a selected list of order coefficients. It merges only explicit isometries and verifies that the remaining choices have distinct second minima. It checks nine candidate blocks and finds a competing type at the threshold only for $d=23$, in the eleven nonsquare classes. A separate direct enumeration of the two ternary forms, once per class, must give signed primitive counts **2 and 0** at the stated first positive norm.

These finite checks do not extrapolate the bound to large primes. The geometric argument for long axes and the congruence proof for all short axes are mathematical steps.
