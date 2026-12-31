import GrossCrossings.Directional.LensAdjust39
import GrossCrossings.Directional.LensCap39

/-! # Restoring the initial map after a horizontal displacement

First deform a sphere-valued map to its cap. Next move its horizontal
coordinate, keeping the height unchanged before normalization, and apply
the cap throughout this second stage. The combined path fixes the entire
original south-pole locus even if the displacement is nonzero there.
-/

noncomputable section
namespace GrossCrossings.Directional.LensRestore43

open LensSphere31 LensNormalize39 LensCap39

variable {Z : Type*} [TopologicalSpace Z] {n : ℕ} {r : ℝ}

private def early (t : unitInterval) : unitInterval :=
  ⟨min (2 * (t : ℝ)) 1, le_min (mul_nonneg zero_le_two t.property.1) zero_le_one,
    min_le_right _ _⟩

private def late (t : unitInterval) : unitInterval :=
  ⟨max (2 * (t : ℝ) - 1) 0, le_max_right _ _,
    max_le (by linarith [t.property.2]) zero_le_one⟩

private theorem early_cont : Continuous early :=
  ((continuous_const.mul continuous_subtype_val).min continuous_const).subtype_mk _

private theorem late_cont : Continuous late :=
  (((continuous_const.mul continuous_subtype_val).sub continuous_const).max
    continuous_const).subtype_mk _

private theorem stages (t : unitInterval) : late t = 0 ∨ early t = 1 := by
  rcases le_total (2 * (t : ℝ)) 1 with h | h
  · exact Or.inl (Subtype.ext (max_eq_right (sub_nonpos.mpr h)))
  · exact Or.inr (Subtype.ext (min_eq_right h))

private def slide (z : E n × ℝ) (v : E n) (s : unitInterval) : E n × ℝ :=
  (z.1 + (s : ℝ) • (v - z.1), z.2)

private theorem slide_ne {z : E n × ℝ} {v : E n} (hu : normSq z = 1)
    (hd : dist v z.1 < 1 / 2) (s : unitInterval) : slide z v s ≠ 0 := by
  apply LensAdjust39.pair_ne_zero hu
  rw [dist_eq_norm_sub, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg s.property.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) s.property.2).trans_lt
    (by rwa [dist_eq_norm_sub] at hd)

private theorem cap_segment {z : E n × ℝ} (hu : normSq z = 1)
    (hr : 0 < r) (hr' : r < 1) (t : unitInterval) : interp z (cap r z) t ≠ 0 :=
  interp_ne_zero hu (LensCap39.sphere hr hr' z hu)
    (fun he => LensCap39.ne_neg hr hr' z hu (neg_eq_iff_eq_neg.mpr he).symm) t

/-- At nonpositive height the capped endpoint is independent of the horizontal vector. -/
theorem cap_normalize_south (v : E n) {s : ℝ} (hs : s ≤ 0) (hr : 0 ≤ r) :
    cap r (normalize (v,s)) = (0,-1) := by
  apply LensCap39.south
  change (Real.sqrt (normSq (v,s)))⁻¹ * s ≤ r
  exact (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (Real.sqrt_nonneg _)) hs).trans hr

/-- The path depends only on the values of the two input maps at a point. -/
theorem restore (F : Z → E n × ℝ) (a : Z → E n) (hF : Continuous F) (ha : Continuous a)
    (hu : ∀ x, normSq (F x) = 1) (hd : ∀ x, dist (a x) (F x).1 < 1 / 2)
    (hr : 0 < r) (hr' : r < 1) :
    ∃ H : Z × unitInterval → E n × ℝ, Continuous H ∧ (∀ z, normSq (H z) = 1) ∧
      (∀ x, H (x,0) = F x) ∧
      (∀ x, H (x,1) = cap r (normalize (a x, (F x).2))) ∧
      (∀ x, F x = (0,-1) → ∀ t, H (x,t) = (0,-1)) ∧
      ∀ x y, F x = F y → a x = a y → ∀ t, H (x,t) = H (y,t) := by
  let V (z : Z × unitInterval) := slide (F z.1) (a z.1) (late z.2)
  have hV : Continuous V := by
    have hs : Continuous (fun z : Z × unitInterval => (late z.2 : ℝ)) :=
      continuous_subtype_val.comp (late_cont.comp continuous_snd)
    have hf := hF.comp (continuous_fst (Y := unitInterval))
    exact (hf.fst.add (hs.smul ((ha.comp continuous_fst).sub hf.fst))).prodMk hf.snd
  have hv (z) : V z ≠ 0 := slide_ne (hu z.1) (hd z.1) _
  let G (z) := normalize (V z)
  have hG : Continuous G := continuous_normalize hV hv
  have hg (z) : normSq (G z) = 1 := normSq_normalize (hv z)
  let W (z : Z × unitInterval) := interp (G z) (cap r (G z)) (early z.2)
  have hW : Continuous W := by
    have ht : Continuous (fun z : Z × unitInterval => (early z.2 : ℝ)) :=
      continuous_subtype_val.comp (early_cont.comp continuous_snd)
    exact ((continuous_const.sub ht).smul hG).add
      (ht.smul ((continuous_cap n r).comp hG))
  have hw (z) : W z ≠ 0 := cap_segment (hg z) hr hr' _
  let H (z) := normalize (W z)
  have first (x : Z) (t : unitInterval) (ht : late t = 0) : G (x,t) = F x := by
    simp [G, V, ht, slide]
    exact normalize_of_unit (hu x)
  have last (x : Z) (t : unitInterval) (ht : early t = 1) : H (x,t) = cap r (G (x,t)) := by
    simp only [H, W, ht, interp_one]
    exact normalize_of_unit (LensCap39.sphere hr hr' _ (hg (x,t)))
  refine ⟨H, continuous_normalize hW hw, fun z => normSq_normalize (hw z), ?_, ?_, ?_, ?_⟩
  · intro x
    have ht : early 0 = 0 := Subtype.ext (by simp [early])
    have hs : late 0 = 0 := Subtype.ext (by simp [late])
    simp only [H, W, ht, interp_zero, first x 0 hs]
    exact normalize_of_unit (hu x)
  · intro x
    have ht : early 1 = 1 := Subtype.ext (by norm_num [early])
    have hs : late 1 = 1 := Subtype.ext (by norm_num [late])
    rw [last x 1 ht]
    simp [G, V, slide, hs]
  · intro x hx t
    rcases stages t with ht | ht
    · have he : G (x,t) = (0,-1) := (first x t ht).trans hx
      have hcap : cap r ((0 : E n), -1) = (0,-1) :=
        LensCap39.south _ ((neg_nonpos.mpr zero_le_one).trans hr.le)
      simp only [H, W, he, hcap, interp, ← add_smul, sub_add_cancel, one_smul]
      exact normalize_of_unit (by simp [normSq])
    · rw [last x t ht]
      exact cap_normalize_south (V (x,t)).1 (show (F x).2 ≤ 0 by simp [hx]) hr.le
  · intro x y hf ha' t
    simp only [H, W, G, V, hf, ha']

#print axioms cap_normalize_south
#print axioms restore

end GrossCrossings.Directional.LensRestore43
