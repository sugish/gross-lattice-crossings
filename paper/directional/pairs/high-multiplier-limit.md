# What the pooled multiplier bounds leave open at one

Use [the rotation notation](high-limit-rotation.md#1-statements).
For a bounded input $g$ let $F_g$ denote the high-conductor sum
with $g$ replacing $D_P$. For a subset of the primes let $Q_*$
denote the full rotated prime sum restricted to that subset.
There are choices, made once per scale $P$ and common to **all**
rows and multipliers, for which
$$
               Q_*(1)=0,\qquad F_g(1)=-(1+o(1))P .
$$
Yet these two functions satisfy the simultaneous pooled estimates
for every fixed $0.25025<\alpha\le1$ and $P^\alpha\le A\le P$.
In particular the second-moment bounds and the principal main term
alone do not certify the specified multiplier. The examples change
the inputs. They give no counterexample for the full prime set
or for the signed factorization coefficient $D_P$.

## One common exceptional set

Write $J=P^{0.24975}$, $H=P^{0.249875}$, $L=\log P$ and
$Y_r=4qH$. In each row take
$$
 E_r=\{n\in(Z_r,Z_r+5Y_r]: n\equiv3\bmod4,\
           n\equiv-4j^2\bmod q\text{ for some }j\in\mathcal J_r\},
 \qquad E=\bigcup_r E_r .
$$
Here $\mathcal J_r$ includes the rounding and unit conditions.
The [row spacing](strip-balanced-model.md#1-rows-and-weights)
is $\gg P^{7/8}$, whereas $Y_r\asymp P^{0.749875}$.
Thus even the enlarged windows are disjoint and the restriction
of $E$ to each one is exactly $E_r$. The rounded interval has
$O(J)$ choices of $j$. Each gives $O(H)$ integers in its class,
so $|E_r|\ll JH$ and $|E|\ll\mathcal M$.

Take **all primes outside $E$** and put $g=-\mathbf1_E$.
Neither input depends on the multiplier or on $A$. At one, every
prime tested by the full unit congruence belongs to $E$, giving
$Q_*(1)=0$. For the other example,
$$
 F_g(1)=-\sum_{n\in E} W_n^{\rm high}.
$$
By [the pointwise projection estimate](strip-support.md#4-what-survives-in-the-large-conductors),
$W_n^{\rm high}=a_n^{\rm unit}+O((P/\mathcal M)P^{-0.1255+o(1)})$.
The unit input is supported in $E$ and has mass $P-o(P/L)$
by the nonunit estimate there. The pointwise errors sum to
$O(P^{1-0.1255+o(1)})$ on $E$, as required.

## Why the averages persist

With $\delta,\delta_1$ as in [the pooled fourth moment](high-limit-pooled.md)
and $\|Z\|_A^2=A^{-1}\sum_{1\le\lambda\le A}|Z(\lambda)|^2$, we have
$$
 \|F_g\|_A\ll P^{1-\delta+o(1)},\qquad
 \|Q_*-Q_{*,{\rm pr}}\|_A\ll P^{1-\delta_1+o(1)},\qquad
 Q_{*,{\rm pr}}(\lambda)=(1+o(1))B_P .
$$
Indeed [the duality proof](high-lower-rotations.md#4-duality-and-the-common-set-of-multipliers)
uses boundedness and independence from $\lambda$ for the
nonprincipal terms. This applies both to $g$ in the high projection
and to the indicator of the retained primes in the full congruence.
For the principal term, at each fixed $j$ in the prime number
theorem step we have removed at most $O(JH)$ integers in the
window, with weight $O(W_1(j/H))$ each. Since
$JH/(Y_r/L)\ll LP^{-0.25025}$, the row main term is unchanged
to relative $o(1)$, uniformly in the row. The same rows vanish
at nonunit multipliers as before. This proves the displayed bounds
and hence the same simultaneous exception estimate
$O(A P^{-2\delta_1+o(1)})$ at threshold $P/L^2$ for the two fluctuations.
