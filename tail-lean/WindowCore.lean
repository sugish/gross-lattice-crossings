import PrimeBounds
import OrderSymmetry
import SignalReal
import SignalSigns

/-!
# The common analytic core
Only the zero count on a dyadic interval still needs to be supplied to
get a witness. No explicit formula is used for the moving zero sum.
-/
noncomputable section
namespace WindowCore
open GrossTail24 DirichletCharacter Height24 VerifiedZeros Filter
open Spectrum ResidueCount Set MeasureTheory

theorem dyadic_count
    (hz : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      |(Zeta23.zetaZeroConfig.N T (2*T) : ℝ) - T/(2*Real.pi)*Zeta23.ell1 T| ≤ C*Real.log T)
    (hl : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 1 < q → χ.IsPrimitive →
      ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      |(Zeta23.ThmE.NcountL χ T (2*T) : ℝ) -
        T/(2*Real.pi)*Zeta23.ThmE.ell1q q T| ≤ C*Real.log T)
    (χ : Char24) : RvmSlope.DyadicCount χ.conductor (Count χ) := by
  rcases (Nat.one_le_iff_ne_zero.mpr χ.conductor_ne_zero).eq_or_lt with h|h
  · obtain ⟨C,T₀,hc⟩ := hz
    refine ⟨C,T₀,fun T hT => ?_⟩
    rw [zeta_count χ h.symm, ← h]
    simpa only [Zeta23.zetaZeroConfig_N, Zeta23.ell1, Zeta23.l, RvmSlope.ell1q,
      Nat.cast_one, one_mul] using hc T hT
  · let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    obtain ⟨C,T₀,hc⟩ := hl χ.conductor χ.primitiveCharacter h χ.primitiveCharacter_isPrimitive
    refine ⟨C,T₀,fun T hT => ?_⟩
    rw [level_count]
    exact hc T hT

theorem mass : GlueSeries.BinBound F b := by
  obtain ⟨C,hC,h⟩ := bins
  have H (a d : ℕ) (hd : 1 ≤ d) (hd' : d ≤ 25) :
      GlueSeries.BinBound F (LongWindows.part a d) := Spectrum.bin hC (h F) _ _ hd hd'
  exact GlueSeries.sum_bin LongWindows.identity
    (H 13 3 (by decide) (by decide)) (H 17 1 (by decide) (by decide))
    (H 19 5 (by decide) (by decide)) (H 23 25 (by decide) (by decide))

theorem reality (u : ℝ) : (SignalSigns.R u : ℂ) = MovingSeries.signal F b u :=
  SignalReal.real OrderSymmetry.symm u

def both (f : ℝ → ℝ) : Prop :=
  ∃ c > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ U : ℝ, Real.log 21 ≤ U →
    δ*L < volume.real (Icc U (U+L) ∩ {u | c < f u}) ∧
    δ*L < volume.real (Icc U (U+L) ∩ {u | c < -f u})

theorem zero_signs (h : Survival.Many) : both SignalSigns.R := by
  obtain ⟨T,⟨t,ht,hb⟩,hT⟩ := ((Survival.dyadic h).and (eventually_gt_atTop 0)).exists
  exact SignalSigns.positive reality ⟨2*T, by positivity, Spectrum.mem hT ht⟩ hb mass

theorem count_signs (h : Survival.Many) (he : ExplicitInput.Lemma4) :
    both TailObservable.Y := by
  obtain ⟨T,⟨t,ht,hb⟩,hT⟩ := ((Survival.dyadic h).and (eventually_gt_atTop 0)).exists
  obtain ⟨C,hC,hm⟩ := bins
  obtain ⟨V,hV,ha⟩ := ExplicitInput.approximation he hC (hm F) hT ht
  exact GrossFrequency.exists_positive hb hV ha

end WindowCore
end
#print axioms WindowCore.dyadic_count
#print axioms WindowCore.mass
#print axioms WindowCore.zero_signs
#print axioms WindowCore.count_signs
