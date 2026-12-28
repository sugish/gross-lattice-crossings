import GrossCrossings.Directional.SharpWindow
import GrossCrossings.Directional.PartnerScaleProbability
import GrossCrossings.Directional.PartnerScaleMean
import GrossCrossings.Directional.PartnerIncidenceMean
import GrossCrossings.Directional.PartnerIncidenceSmooth

/-!
# The analytic grid on the arithmetic source rows

The source labels are exactly the representatives 0 ≤ j < D, including
those with weight zero. On the target side every integer numerator is
kept, with precisely the original coprimality and endpoint conventions.
-/

namespace GrossCrossings.Directional.PartnerSharpGrid

open Finset MeasureTheory PartnerScale PartnerIncidence SharpWindow
noncomputable section

def sources (s : Finset ℕ) : Finset Label :=
  (s.sigma range).image fun p => (p.1,(p.2:ℤ))

theorem source_mem {s : Finset ℕ} {i : Label} (hi : i ∈ sources s) : i.1 ∈ s := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
  exact (mem_sigma.mp hp).1

theorem source_range {s : Finset ℕ} {i : Label} (hi : i ∈ sources s) :
    i.2.toNat ∈ range i.1 := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
  simpa using (mem_sigma.mp hp).2

theorem sum_sources (s : Finset ℕ) (F : Label → ℝ) :
    (∑ i ∈ sources s, F i) = ∑ D ∈ s, ∑ j ∈ range D, F (D,j) := by
  rw [sources, sum_image]
  · rw [sum_sigma]
  · rintro ⟨D,j⟩ _ ⟨E,k⟩ _ h
    simp only [Prod.mk.injEq, Nat.cast_inj] at h
    obtain ⟨rfl,rfl⟩ := h
    rfl

variable (s : Finset ℕ) (m : ℕ → ℕ) (w : ℕ → ℕ → ℝ) (η : ℝ) {R : ℝ}
    (hR : 0 < R) (hs : ∀ D ∈ s, 0 < D)
    (hw : ∀ D ∈ s, ∀ j ∈ range D, 0 ≤ w D j)

/-- The source set uses one representative per residue, with no
primitivity restriction on the source unless imposed by its weight. -/
def grid : Grid where
  R := R
  X := X η R
  sources := sources s
  targets := s
  mult := m
  W i := w i.1 i.2.toNat
  R_pos := hR
  X_pos := by unfold X; positivity
  D_pos _ hi := hs _ (source_mem hi)
  W_nonneg _ hi := hw _ (source_mem hi) _ (source_range hi)

theorem targetSet_eq (D : ℕ) :
    (grid s m w η hR hs hw).targetSet D = s.filter (Nat.Coprime D) := by
  ext E
  simp only [Grid.targetSet, grid, mem_filter]
  exact and_congr_right fun _ => Nat.coprime_comm

theorem total_eq (D : ℕ) :
    (grid s m w η hR hs hw).total D = unitMass s m D := by
  rw [Grid.total, targetSet_eq]
  rfl

theorem weight_eq (D j : ℕ) :
    (grid s m w η hR hs hw).W (D,j) = w D j := by
  simp [grid]

theorem smoothed_eq (D j : ℕ) (f : ℝ → ℝ) :
    (grid s m w η hR hs hw).smoothed (D,j) f = smooth s m (X η R) R f D j := by
  rw [Grid.smoothed, targetSet_eq, smooth]
  refine sum_congr rfl fun E _ => ?_
  apply congrArg ((m E:ℝ) * ·)
  refine tsum_congr fun n => ?_
  have he : n.natAbs.Coprime E ↔ Int.gcd n E = 1 := by
    rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast]
  rw [sample,innerTerm]
  by_cases h : n.natAbs.Coprime E
  · rw [if_pos h,if_pos (he.mp h),argument]
    simp only [Int.cast_natCast, Grid.delta, grid, mul_div_assoc]
  · rw [if_neg h,if_neg (mt he.mpr h)]

theorem partners_eq {D : ℕ} (hd : 0 < D) (E j : ℕ) (a b x : ℝ) :
    partners D E j x a b = (numerators a b x D E j : Set ℤ) := by
  ext n
  rw [Finset.mem_coe, mem_numerators hd]
  simp only [partners, Set.mem_ofPred_eq, gap, Int.gcd_eq_natAbs_gcd_natAbs,
    Int.natAbs_natCast, Nat.Coprime, Int.cast_sub, Int.cast_mul, Int.cast_natCast]

theorem K_eq {D : ℕ} (hD : D ∈ s) (j : ℕ) (a b : ℝ) :
    (grid s m w η hR hs hw).K a b (D,j) = K s m a b (X η R) D j := by
  rw [Grid.K, targetSet_eq, K]
  refine sum_congr rfl fun E _ => ?_
  change m E * (partners D E j (X η R) a b).ncard = _
  rw [partners_eq (hs D hD), Set.ncard_coe_finset]

theorem L_eq (D : ℕ) (a b : ℝ) :
    (grid s m w η hR hs hw).L a b D = mean s m a b (X η R) D := by
  rw [Grid.L, total_eq]
  rfl

theorem smoothed_mean_eq (D : ℕ) (I : ℝ) :
    I * ((grid s m w η hR hs hw).delta * (grid s m w η hR hs hw).total D) =
      smoothMean s m (X η R) R I D := by
  rw [total_eq, mul_left_comm, ← mul_assoc]
  rfl

theorem smoothMass_eq (f : ℝ → ℝ) :
    (grid s m w η hR hs hw).smoothMass f =
      ∑ D ∈ s, ∑ j ∈ range D, w D j * smoothMean s m (X η R) R (∫ z, f z) D := by
  rw [Grid.smoothMass]
  change (∑ i ∈ sources s, _) = _
  rw [sum_sources]
  exact sum_congr rfl fun D _ => sum_congr rfl fun j _ =>
    congrArg₂ (· * ·) (weight_eq s m w η hR hs hw D j)
      (smoothed_mean_eq s m w η hR hs hw D _)

theorem smoothError_eq (f : ℝ → ℝ) :
    (grid s m w η hR hs hw).smoothError f =
      discrepancy s w (smooth s m (X η R) R f)
        (smoothMean s m (X η R) R (∫ z, f z)) := by
  rw [Grid.smoothError, discrepancy]
  change (∑ i ∈ sources s, _) = _
  rw [sum_sources]
  refine sum_congr rfl fun D _ => sum_congr rfl fun j _ => ?_
  rw [weight_eq, smoothed_eq, smoothed_mean_eq]

theorem denominator_eq (a b : ℝ) :
    (grid s m w η hR hs hw).denominator a b = mainMass s m a b (X η R) w := by
  rw [Grid.denominator, mainMass]
  change (∑ i ∈ sources s, _) = _
  rw [sum_sources]
  refine sum_congr rfl fun D _ => sum_congr rfl fun j _ => ?_
  rw [weight_eq,L_eq]

theorem relativeError_eq (a b : ℝ) :
    (grid s m w η hR hs hw).relativeError a b = relativeError s m a b (X η R) w := by
  rw [Grid.relativeError,denominator_eq,relativeError,errorMass]
  apply congrArg (· / mainMass s m a b (X η R) w)
  change (∑ i ∈ sources s, _) = _
  rw [sum_sources]
  refine sum_congr rfl fun D hD => sum_congr rfl fun j _ => ?_
  rw [weight_eq,K_eq s m w η hR hs hw hD,L_eq]

end
end GrossCrossings.Directional.PartnerSharpGrid
