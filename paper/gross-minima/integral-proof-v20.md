# Checking the real volume in the cubic return theorem

This guide follows (H3)–(H7) of the [Haar return note](return-haar-v19.md).
The Lean namespaces below share the prefix `GrossCrossings.Directional`.
For a local check, run the following from the repository's `lean` directory.

~~~sh
lake build GrossCrossings.Directional.ReturnVolumeLocal GrossCrossings.Directional.ReturnDomainUniform
~~~

## From a completed matrix to (H6)

[ReturnDomain.Space](../../lean/GrossCrossings/Directional/ReturnDomain.lean)
orders the five coordinates as $((X,Y_1,Z),(A,B_1))$. The measure is
ordinary product Lebesgue volume, with the Euclidean metric on the first
three coordinates. The product norm on the five coordinates is the maximum
of the Euclidean norm and the absolute values of the last two coordinates.

For $s>0$ and $r>0$, [ReturnVolume.window](../../lean/GrossCrossings/Directional/ReturnVolumeWindow.lean)
requires the first two leading minors to be positive. A real last diagonal
entry $\ell$ must give determinant $r^3$ and all three diagonal cofactors
divided by $r^2$ at most $\exp(2s/3)$. In the arithmetic application $r^3=2p$.
The [completion and cofactor identities](../../lean/GrossCrossings/Directional/ReturnDomainMatrix.lean)
eliminate $\ell$ in `window_eq`. Subtract one from both sides of each
inequality and divide by $s$. The [limits](../../lean/GrossCrossings/Directional/ReturnDomainLimits.lean)
give the three weak inequalities (H6) via `mem_domain_iff`.

[Stability](../../lean/GrossCrossings/Directional/ReturnDomainIndicator.lean)
allows the coordinates to move. The [uniform bounds](../../lean/GrossCrossings/Directional/ReturnDomainUniform.lean)
on compact sets sandwich the test between level shifts of $-\varepsilon$
and $+\varepsilon$. The [boundary proof](../../lean/GrossCrossings/Directional/ReturnDomainBoundary.lean)
gives `ae_regular` and `volume_frontier` for the limiting domain.

## Volume and normalization

For $w=(X,Y_1,Z)$ the [triangle section](../../lean/GrossCrossings/Directional/ReturnVolumeSlice.lean)
has area $\max(2-\|w\|^2,0)^2/2$, including empty and degenerate sections.
Fubini and the [radial integral](../../lean/GrossCrossings/Directional/ReturnVolumeRadial.lean)
give `domain_real` with the sphere factor $3\,\mathrm{vol}(B_3)=4\pi$,

$$
 V=4\pi\int_0^{\sqrt2} \tfrac12(2-t^2)^2 t^2\,dt=128\sqrt2\,\pi/105.
$$

[ReturnVolume.local_integral](../../lean/GrossCrossings/Directional/ReturnVolumeLocal.lean)
uses dominated convergence for every fixed integrable real test as $s\downarrow0$.
The scale $r(s)$ need only be eventually positive. For any fixed measurable
set of finite volume containing (H6), `local_constant` gives the limit $V$
after intersection with that set. The closed product ball of radius two
is one such cutoff (`ball_cutoff`). This argument gives no rate.

## What is needed from the integer count

(H3) uses the arithmetic factor $1/(28\zeta(3))$ for each parity of $(x,y)$
with $a,b$ even and $u$ odd. Substituting $Th\sim2ps^{7/2}$ and volume $V$ gives the input
to [ReturnVolume.main_term](../../lean/GrossCrossings/Directional/ReturnVolume.lean).
The four weights from [ReturnArithmetic](../../lean/GrossCrossings/Directional/ReturnArithmetic.lean)
are halved from their integer encoding. They sum to $3+3/2+3/2+1=7$.
Thus (H7) gives $7\cdot 2V/(28\zeta(3))=64\sqrt2\pi/(105\zeta(3))$
after dividing by $ps^{7/2}$. Lean uses the real part of the Riemann zeta
value at three. `aggregate_error` bounds the combined absolute error by
seven times a common per-parity bound. `local_coefficient` recovers the
same constant from the local real volumes.

These theorems do not prove (H3) or its exceptional-set estimate.
The congruence enforcing integrality of $\ell$, the content sieve in
(H4), the low-frequency analysis around (H5), and the high-frequency
bounds in Section 3 require separate arithmetic arguments. Passing from
boxes to the moving prime window and converting matrix counts to geometric
classes also require the arguments in Sections 4–5 of the Haar return note.
