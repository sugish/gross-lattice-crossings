# Type I with a fixed congruence on the product

Let $Q\ge1$ be fixed and $(a,Q)=1$. In the notation of
[the strip estimate, Section 5](strip-mean.md#5-arbitrary-intervals-and-divisor-weights),
replace both sequences by their restrictions to $u\equiv a\bmod Q$.
Then (7) holds with the additional factor
$\mathbf1_{mn\equiv a\bmod Q}$ inside the innermost sum, and hence
the normalized difference $w_u\mathbf1_{u\equiv a\bmod Q}$ satisfies
the same Type I bound. The divisor moment and pointwise lower bound
(8)–(9) persist by restriction. Constants may depend on $Q$.
There is no restriction on $(n,d)$ or $(v,d)$.

**Proof.** We have $(d,Q)=1$ for large $P$ by roughness. The
absolute estimate for $(m,d)>1$ is unchanged. For $(m,d)=1$
partition the contributing $m$ into the finitely many unit classes
$j\bmod Q$. Then $n\equiv n_j=a\bar j\bmod Q$.
Use the unrestricted version $c=1$ of
[the two Poisson expansions](strip-mean.md#2-completing-the-two-smooth-variables).
By the Chinese remainder theorem the first expansion, for fixed $v$,
is

$$
 \frac{Y}{mdQ}\sum_{k\in\mathbb Z}
 \widehat W\left(-\frac{kY}{mdQ}\right)
 e\left(\frac{kX}{mdQ}\right)
 e_Q(-k\bar d n_j)\, e_d(k\overline{4mQ}\,v^2).
$$

The zero mode after weighting and summing over $v$ is
$Y\mu_d\widehat W(0)/(mQ)$, also the zero mode for the comparison
term on $n\equiv n_j\bmod Q$. Its other comparison modes are
negligible since $Y/(mQ)$ grows by a fixed power.

For $k=gl\ne0$, $g=(k,d)$ and $f=d/g$, the new factor
$e_Q(-k\bar d n_j)$ is independent of $m$ within the class.
In (4) the Jacobi multiplier acquires $(Q/f)$, and the last
exponential becomes $e_f(-mQ\bar l s^2)$. Thus (5) becomes

$$
 mQ\xi_{l,s}-\frac{mQs^2}{lf}+\frac{glX}{mdQ},
 \qquad \xi_{l,s}=\bar f s^2/l\bmod1 .
$$

Every retained block has $L\le Q P^\epsilon K/g$. The distinct
frequencies $Q\xi_{l,s}$ still have denominators at most $2L$,
so their spacing is at least $1/(4L^2)$. Multiplication by $Q$
has at most $Q$ preimages on the circle. Cauchy therefore increases
the bound (6) for the sum of squared multiplicities by at most
a factor $Q$. After Cauchy in $m$ the sum of squares may again
be enlarged to all $m$ using this fixed-class formula. The derivative
and neighbor estimates of Section 4 change only by constants
depending on $Q$, giving (2) with the same exponents.

Finally the smooth cell cutoffs, including the positive majorants
for endpoint cells in Section 5, apply with the same progression
in both terms. The factor $1/Q$ in their main terms and the fixed
number of classes do not affect the power saving. This proves the
claim for intervals chosen independently for every $m$.
