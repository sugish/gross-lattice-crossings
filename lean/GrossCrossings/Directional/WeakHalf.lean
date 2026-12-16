import GrossCrossings.Directional.RelatedReduction
import GrossCrossings.Directional.CoarseRelated
import GrossCrossings.Directional.SaturatedExtension
import GrossCrossings.Directional.Rigidity

/-!
# A one-sided half-prime bound without geometric hypotheses

The first argument centers the original left lattice, preserving an
integral isometry. In the absence of an excess through the inclusive
cutoff, the bound for unrelated centered pairs gives a contradiction
at the next integer. Neither argument requires a prior crossing.
-/

namespace GrossCrossings.Directional

open WitnessBridge

/-- One-sided domination through the half-prime cutoff forces an isometry.
The input uses a strict upper bound on the norm, hence the successor. -/
theorem related_of_before_half {p : ℕ} {M N : Mat} (hp : p.Prime)
    (hp0 : 138240 ≤ p) (hm : Admissible p M) (hn : Admissible p N)
    (hb : Before M N ((p/2 + 1 : ℕ) : ℤ)) : Related M N := by
  obtain ⟨c,k,W,b,v,u,hd,hc,hk,hkb,hw,hw',ht,ht',hT,hmin⟩ :=
    related_centered hp.pos hm
  have hbefore : Before (polar c k W b v u) N ((p/2 + 1 : ℕ) : ℤ) := by
    unfold Before at hb ⊢
    rwa [hc.count]
  by_contra h
  have hne : ¬ Related (polar c k W b v u) N :=
    fun hr => h (hc.symm.trans hr)
  have hbound := CoarseHalf.related (H := p/2 + 1) hp hp0
    (saturatedExtension p) (short_basis_rigidity hp) (SmallAxisRelated.of_prime hp (by omega))
    hn hd hk hkb (pow_le_pow_left₀ hw hw' 2) rfl rfl rfl rfl ht ht' hT hmin hbefore hne
  omega

/-- Each ordered pair is isometric or has a strict primitive excess
of the left lattice at a positive norm at most floor(p/2). -/
theorem weakCovers_half {p : ℕ} (hp : p.Prime) (hp0 : 138240 ≤ p) :
    WeakCovers p (p/2) := by
  intro M N hm hn
  by_cases hr : Related M N
  · obtain ⟨Q,_,hQ⟩ := hr
    exact Or.inl ⟨Q,hQ⟩
  right
  by_contra h
  apply hr
  apply related_of_before_half hp hp0 hm hn
  intro n hn₀ hn₁
  exact le_of_not_gt fun hgt => h ⟨n,hn₀,by omega,hgt⟩

end GrossCrossings.Directional
