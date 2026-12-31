# A based reflection gives the additive inverse

This note supplies the inverse in the **untwisted** part of Borsuk
addition in [Lemma 2 of the cellular argument](lens-cellular-v36.md).
It applies to the scalar classes in the
[primary comparison](lens-primary-v40.md). The argument is geometric
and does not use the classification of self-maps of a sphere by degree.

Let $D\subset B$ be a finite CW pair. Use the round sphere
$$
 S^d=\{(a,b,h)\in\mathbb R\oplus\mathbb R^{d-1}\oplus\mathbb R
       \mid a^2+\|b\|^2+h^2=1\},
 \qquad e=(0,0,-1).
$$
A map of pairs takes $D$ to $e$, and homotopies of such maps fix $D$
at $e$. Assume the classes have a commutative monoid structure with
identity the constant class $[e]$, and addition is given by folding
whenever the inputs are never both different from $e$. These are the
properties used below. They hold in the range $d\ge2$ and
$\dim B\le 2d-2$ of Lemma 2.

**Proposition.** For $R(a,b,h)=(-a,b,h)$ and every such $f:B\to S^d$,
$$
 [f]+[R\circ f]=[e].
$$
Consequently the monoid is a group, and postcomposing one scalar
representative with $R$ reverses the sign of its term in a sum.

## Proof

**A pointed cap.** Fix $0<c<1$. For $u=(a,b)$ and $r_+=\max(r,0)$ put
$$
 C(u,h)=\left(
 \frac{2}{1-c}\sqrt{\frac{(h-c)_+}{1+h_+}}\,u,
 \frac{2(h-c)_+}{1-c}-1
 \right).
$$
This continuous map equals $e$ at heights $h\le c$. For $h>c$ the
squared horizontal length is $4(h-c)(1-h)/(1-c)^2$, which is one
minus the squared new height. Both poles are fixed. If $u\ne0$ the
new horizontal vector is a nonnegative multiple of $u$, so $C(x)$
is never $-x$. Thus
$$
 (x,s)\longmapsto
 \frac{(1-s)x+sC(x)}{\|(1-s)x+sC(x)\|},\qquad 0\le s\le1,
$$
is a pointed homotopy from the identity to $C$.

**Two representatives in the wedge.** Rotate the $(a,h)$ plane by
$$
 U_\theta(a,b,h)=
 (a\cos\theta-h\sin\theta,\ b,\ a\sin\theta+h\cos\theta),
 \qquad 0\le\theta\le\pi/2 .
$$
The height of $U_\theta(e)$ is $-\cos\theta\le0$, so the entire path
$C U_\theta$ fixes $e$. The order matters here since $U_\theta$ alone
moves the basepoint. Write $U=U_{\pi/2}$. The preceding two homotopies,
first to $C$ and then to $CU$, give pointed homotopies
$\mathrm{id}\simeq CU$ and, by precomposition, $R\simeq CUR$.
The first final map differs from $e$ only when $a>c$ and the second
only when $a<-c$. Their wedge fold is exactly
$$
 x=(a,b,h)\longmapsto CU(|a|,b,h).
$$
Indeed the sign of $a$ selects the corresponding branch, and on
$|a|\le c$ both give $e$.

**A contraction fixing the basepoint.** The fold factors through the
closed hemisphere $a\ge0$. Projection to $y=(b,h)$ identifies this
hemisphere with the closed unit ball, sending $e$ to $y_e=(0,-1)$.
For $y_s=(1-s)y+s y_e$ the formula
$$
 (x,s)\longmapsto CU\bigl(\sqrt{1-\|y_s\|^2},\,y_s\bigr)
$$
is continuous by convexity of the ball. It starts at the fold, ends at
$CU(e)=e$ and fixes $e$ throughout. Precomposing with $f$ proves the
proposition relative to $D$. $\square$

For the scalar error $E=Z-X_1-X_2$ one may therefore use $Z$ and the
two reflected classes $R X_1,R X_2$. The reflection is on the ordinary
sphere **after** expressing a section in a chosen frame. A real coordinate
reflection need not commute with the scalar character of a complex
bundle. No fiberwise inverse for the twisted target monoid is asserted.
