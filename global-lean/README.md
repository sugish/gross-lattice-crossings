# A prescribed quaternion algebra with no isomorphism input

Start with [intrinsic_limits and intrinsic_maximum](Intrinsic.lean).
Fix a rational subalgebra $A_p$ of the real Hamilton quaternions.
For each sufficiently large prime assume only

* $\dim_{\mathbb Q} A_p=4$,
* the center consists of rational scalars,
* for every prime $\ell$, including 2, every nonzero element of
  $\mathbb Q_\ell\otimes_\mathbb Q A_p$ is a unit if and only if
  $\ell=p$ (the equivalence concerns the whole division property).

The embedding into the Hamilton quaternions fixes the real type.
There is no chosen pair of generators, reference maximal order,
quaternion presentation or isomorphism between algebras in the input.

Let $B(A_p)$ be the largest first strict excess over ordered pairs of
maximal orders up to conjugation by the units of $A_p$. Use signed
primitive Gross counts as in the [definition](../paper/directional/limits/ramified.md).
For each such $p\ge1\,468\,408$ the maximum is attained and equals
the matrix cutoff, with

$$
 p<6B(A_p),\qquad 23B(A_p)\le8p+121.
$$

Along the primes, the theorem gives the same spectrum as for the
matrix maximum and

$$
 \liminf B(A_p)/p=1/6,\qquad \limsup B(A_p)/p=8/23,\qquad
 \limsup (23B(A_p)-8p)=121.
$$

The family may be specified arbitrarily away from the prime tail.

## Where the old hypothesis went

1. The dimension and center force noncommutativity. For a noncommuting
   pair $x,y$, take $i=[x,y]$ and $j=[x,i]$. If $j=0$ then
   $i^2=[x,yi]$ has real part zero, impossible for a nonzero pure
   quaternion. Since $i^2$ is scalar, $ij=-ji$.
   [PureCommutators](PureCommutators.lean).
2. The center makes each squared norm a positive rational. Multiplication
   by its denominator gives a generator of positive integral squared
   norm. The two generators now give a rational presentation and
   its [scalar extensions](LocalTensor.lean).
   [RescalePure](RescalePure.lean) · [Construction](Intrinsic.lean).
3. Equal finite division sets and definiteness give equal global
   invariants of the pure ternary forms. The Brauer invariant recovers
   the quaternion class. [SameRamification](SameRamification.lean)
   · [External declarations and proof](../paper/directional/limits/global-input.md).
4. [ArbitraryModel](ArbitraryModel.lean) proves the precise proposition
   used in [PrescribedModel](../lean/GrossCrossings/Directional/PrescribedModel.lean).
   Starting at $p=138240$ the local calculation for every trace basis
   supplies the needed ramification. The conclusion is the property
   [RationalClass](../lean/GrossCrossings/Directional/GrossFixedAlgebra.lean)
   for the specified algebra.

All four steps and the conclusion elaborate in one Lean 4.38.0-rc2
environment. The [prime-counting distribution and oscillations](../tail-lean/)
have a separate Lean 4.35.0 build. Its transfer theorem takes the
eventual rational classification proved here. Applying the two results
is a mathematical inference across builds. The analytic proof is
outside this kernel replay.

## Rebuild and audit

Use Python 3.10 or later, Git and Lean 4.38.0-rc2 on PATH. Use a fresh
directory alongside this repository. The commands below use a POSIX
shell. On Windows the Python driver and the same Lean commands work
with native paths. The single external project is
[Tau Ceti at 234714a1](https://github.com/TauCetiProject/TauCeti/tree/234714a1a489a8e5fb9e014c0882eb7973da31ee).
Its manifest pins mathlib at 3b556f81.

~~~sh
git clone --depth 1 --branch v4.38.0-rc2 https://github.com/TauCetiProject/TauCeti.git tc438
cd tc438
lake exe cache get
lake cache get --package=TauCeti --mappings-only --rev=234714a1a489a8e5fb9e014c0882eb7973da31ee
LAKE_ARTIFACT_CACHE=true lake build \
  +TauCeti.NumberTheory.LocalField.QuadraticForm.Brauer:olean \
  +TauCeti.NumberTheory.QuadraticForm.Global.CompleteInvariant:olean \
  +TauCeti.NumberTheory.QuadraticForm.Global.Rat:olean \
  +TauCeti.NumberTheory.Quaternion.Ramification.Basic:olean \
  +TauCeti.Algebra.Quaternion.BaseChange:olean
cd ..
python3 gross-lattice-crossings/global-lean/replay.py --tau tc438 --out gross438 --kernel
~~~

The [driver](replay.py) verifies the two revisions and the Lean
version, copies the dependency closure to a new directory, and
checks each expected old line before applying the [compatibility
edits](compatibility.json). The changes in 18 files concern Lean
elaboration, proof tactics and the updated algebra-equivalence API.
The original sources stay untouched. No previous Gross lattice
object directory is on the import path. The 138 imported project
modules and seven local files form the 145-module build.

[AuditGlobal](AuditGlobal.lean) checks the transitive axioms of 13
results. The [recorded output](axioms.txt) includes the full type of
the last theorem. [KernelGlobal](KernelGlobal.lean), adapted from the
[earlier driver](../tail-lean/LawKernel.lean), traverses types and
proof terms, rejects unsafe and partial dependencies, and allows only
propext, Classical.choice and Quot.sound. It replays the reachable
declarations into an empty kernel environment, then checks each
theorem's type and universe parameters against the source. This is a
local check. Repository CI exercises the separate Lean 4.33.1 package.
