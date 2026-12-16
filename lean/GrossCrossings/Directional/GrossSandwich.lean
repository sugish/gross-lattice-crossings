import GrossCrossings.Directional.GrossMaximalLimits

/-!
# A one-sided transfer of the lower limit

One reference order per large prime is enough for the upper comparison.
For the reverse direction it suffices to produce a pair in that same
rational algebra. No identification of other rational spans is needed.
-/

open Filter Topology
namespace GrossCrossings.Directional.GrossBridge
open GrossModel OrderSubring
noncomputable section

variable {p : ℕ} {S : Subring H} {A : Subalgebra ℚ H}

/-- Restricting to a single rational algebra cannot increase the
uniform cutoff. There is no global classification hypothesis. -/
theorem maximal_le_type (hp : p.Prime) (hs : 1468408 ≤ p)
    (O : TraceBasis p S) (hA : Algebra.adjoin ℚ (S : Set H) = A) :
    maximalMaximum A ≤ typeMaximum p := by
  subst A
  have : FiniteDimensional ℚ (Algebra.adjoin ℚ (S : Set H)) :=
    Module.Finite.of_basis (rationalBasis O)
  apply Nat.sInf_le
  exact (maximal_iff_rational hp O rfl).mpr (rational_of_type hp.pos (type_cover hp (by omega)))

theorem maximal_cover_model (hp : p.Prime) (hs : 1468408 ≤ p)
    (O : TraceBasis p S) (hA : Algebra.adjoin ℚ (S : Set H) = A) :
    MaximalCovers A (maximalMaximum A) := by
  subst A
  exact Nat.sInf_mem (s := {B | MaximalCovers (Algebra.adjoin ℚ (S : Set H)) B})
    ⟨_,maximal_upper hp hs O⟩

private theorem type_frequent :
    ∃ᶠ p in throughPrimes, primeRatio typeMaximum p ≤ 1 := by
  have ha : AccPt (1/6 : ℝ) (𝓟 (primeSpectrum (primeRatio typeMaximum))) :=
    (type_spectrum.2.2.2.2.2 _).mpr rfl
  have hc : IsClosed (primeSpectrum (primeRatio typeMaximum)) := isClosed_setOfPred_clusterPt
  have hm : MapClusterPt (1/6 : ℝ) throughPrimes (primeRatio typeMaximum) :=
    hc.closure_subset (mem_closure_iff_clusterPt.mpr ha.clusterPt)
  have h := mapClusterPt_iff_frequently.mp hm (Set.Iio 1) (Iio_mem_nhds (by norm_num))
  exact h.mono (fun _ hx => le_of_lt (Set.mem_Iio.mp hx))

/-- Only an upper comparison and a lower witness inside the selected
algebra are needed for the lower limit. -/
theorem maximal_sandwich (A : ℕ → Subalgebra ℚ H)
    (h : ∀ p : ℕ, p.Prime → 1468408 ≤ p →
      ∃ S : Subring H, Nonempty (TraceBasis p S) ∧
        Algebra.adjoin ℚ (S : Set H) = A p ∧ p < 6 * maximalMaximum (A p)) :
    liminf (primeRatio (fun p => maximalMaximum (A p))) throughPrimes = 1/6 := by
  let f := primeRatio (fun p => maximalMaximum (A p))
  have hb : ∀ᶠ p in throughPrimes, (1/6 : ℝ) ≤ f p ∧ f p ≤ primeRatio typeMaximum p := by
    rw [throughPrimes, eventually_inf_principal, eventually_atTop]
    refine ⟨1468408, ?_⟩
    intro p hs hp
    obtain ⟨S,⟨O⟩,hA,hlo⟩ := h p hp hs
    have hpos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.Prime.pos hp)
    constructor
    · apply le_of_lt
      change 1/6 < (maximalMaximum (A p) : ℝ)/p
      apply (div_lt_div_iff₀ (by norm_num : (0:ℝ) < 6) hpos).mpr
      rw [one_mul,mul_comm]
      exact_mod_cast hlo
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (maximal_le_type hp hs O hA)) hpos.le
  have hm : ∃ᶠ p in throughPrimes, f p ≤ 1 :=
    (type_frequent.and_eventually hb).mono (fun _ hx => hx.2.2.trans hx.1)
  have hl : ∀ᶠ p in throughPrimes, 1/6 ≤ f p := hb.mono fun _ hx => hx.1
  have hu : ∀ᶠ p in throughPrimes, f p ≤ primeRatio typeMaximum p := hb.mono fun _ hx => hx.2
  refine le_antisymm ?_ (le_liminf_of_le (IsCoboundedUnder.of_frequently_le hm) hl)
  exact (liminf_le_liminf hu (isBoundedUnder_of_eventually_ge hl)
    (IsCoboundedUnder.of_frequently_le type_frequent)).trans_eq type_liminf

end
end GrossCrossings.Directional.GrossBridge
