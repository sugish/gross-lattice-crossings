import GrossCrossings.Directional.PartnerSieveMass
import GrossCrossings.Directional.PartnerScaleK

/-!
# Sparse partner probability on the primitive determinant box

Use the full residue grid for the normalized analytic second moment.
The source mass and the two subpower estimates can have independent
constants. No counting assumption on the first moment is needed.
-/

open Filter Finset
open scoped Topology

namespace GrossCrossings.Directional.PartnerSieve.Rect
open PartnerScale

noncomputable section

/-- Unnormalize a full-grid estimate and change to the indexing of the
sharp incidence count. The row bound is supplied by the box. -/
theorem sparse_grid {D : ℕ} [NeZero D] {R c : ℝ} (m : ℕ) (w : ℕ → ℝ)
    (hD : (D : ℝ) ≤ 2 * R^2)
    (hrow : (∑ j : ZMod D, w j.val ^ 2) / (D : ℝ) ≤
      (c * h R * (m : ℝ)^2)^2) :
    (∑ j ∈ range D, w j ^ 2) ≤ (2*c*(R*h R)*(m : ℝ)^2)^2 := by
  have he : (∑ j : ZMod D, w j.val ^ 2) = ∑ j ∈ range D, w j ^ 2 := by
    refine sum_bij (fun i _ => i.val) (fun i _ => mem_range.mpr i.val_lt)
      ?_ ?_ (fun _ _ => rfl)
    · intro i _ j _ hij
      simpa only [ZMod.natCast_zmod_val] using congrArg (Nat.cast : ℕ → ZMod D) hij
    · exact fun j hj => ⟨j, mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp hj)⟩
  rw [← he]
  have hpos : (0 : ℝ) < D := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne D))
  refine ((div_le_iff₀ hpos).mp hrow).trans ?_
  have hd' : (D : ℝ) ≤ 4 * R^2 := by linarith only [hD, sq_nonneg R]
  exact (mul_le_mul_of_nonneg_left hd' (sq_nonneg _)).trans_eq (by ring)

private theorem absorb {η ε R : ℝ} (hR : 0 < R) :
    R^ε * R^ε * R^ε * Real.sqrt (delta η R * T R) =
      Real.sqrt (delta (η + 6*ε) R * T R) := by
  rw [deltaT_eq η hR, deltaT_eq _ hR, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hR.le, ← Real.rpow_mul hR.le, ← Real.rpow_add hR,
    ← Real.rpow_add hR, ← Real.rpow_add hR]
  congr 1
  ring

/-- Below the critical exponent the actual sharp count has vanishing
weighted probability of being positive. Only the two second-moment
estimates, nonnegativity and the source mass lower bound are inputs. -/
theorem sparse_probability (Ω : Rect) {η a b d : ℝ} (hη : η < 1 / 7)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (w : ℝ → ℕ → ℕ → ℝ)
    (hw : ∀ᶠ R in atTop, ∀ D ∈ Ω.support R, ∀ j ∈ range D, 0 ≤ w R D j)
    (hgrid : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ R in atTop, ∀ D ∈ Ω.support R, ∀ [NeZero D],
        (∑ j : ZMod D, w R D j.val ^ 2) / (D : ℝ) ≤
          (C * R^ε * h R * (Ω.mult R D : ℝ)^2)^2)
    (hmult : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ R in atTop, (∑ D ∈ Ω.support R, (Ω.mult R D : ℝ)^2) ≤ C * R^ε * T R)
    (hmass : ∀ᶠ R in atTop,
      d * weightScale R ≤ Real.log R ^ 2 * total (Ω.support R) (w R)) :
    Tendsto (fun R => PartnerScale.probability (Ω.support R)
      (PartnerIncidence.K (Ω.support R) (Ω.mult R) a b (X η R)) (w R))
      atTop (𝓝 0) := by
  let ε := (1 / 7 - η) / 12
  have hε : 0 < ε := by unfold ε; linarith
  have hη' : η + 6*ε < 1 / 7 := by unfold ε; linarith
  obtain ⟨A,hA,hg⟩ := hgrid ε hε
  obtain ⟨B₀,hB,hm⟩ := hmult ε hε
  refine ratio_zero
    (fun R => occupied (Ω.support R)
      (PartnerIncidence.K (Ω.support R) (Ω.mult R) a b (X η R)) (w R))
    (fun R => total (Ω.support R) (w R)) weightScale
    (fun R => Real.sqrt (delta (η + 6*ε) R * T R)) 2 hd
    (sparse_decay hη' (Subpower.const (2*A*B₀*(B₀+b))) 2) ?_
  filter_upwards [eventually_gt_atTop (1:ℝ), Ω.box.rows, hw, hg, hm, hmass]
    with R hr hrows hnon hgr hms ht
  refine ⟨weightScale_pos (zero_lt_one.trans hr), occupied_nonneg _ _ _ hnon, ?_, ht⟩
  have hR := zero_lt_one.trans hr
  have hx : 0 < X η R := by unfold X; positivity
  have hT : 0 < T R := by rw [T_eq hR]; positivity
  have hc : b ≤ (B₀+b)*R^ε :=
    (le_add_of_nonneg_left hB.le).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hr.le hε.le))
  have hm₁ : (∑ D ∈ Ω.support R, (Ω.mult R D : ℝ)) ≤ (B₀+b)*R^ε*T R := by
    refine le_trans ?_ (hms.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb.le) (by positivity)) hT.le))
    refine sum_le_sum fun D _ => ?_
    exact_mod_cast (show Ω.mult R D ≤ (Ω.mult R D)^2 by
      nlinarith only [Nat.zero_le (Ω.mult R D)])
  refine (occupied_K (η := η) (u := 2*(A*R^ε)) (v := B₀*R^ε)
    (Ω.support R) (Ω.mult R) (w R) hR (hb.le.trans hc) (by positivity)
    (mul_nonneg ha.le hx.le) (mul_nonneg hb.le hx.le)
    (mul_le_mul_of_nonneg_right hc hx.le) hm₁ hms ?_).trans_eq ?_
  · intro D hD
    obtain ⟨hpos, hbound⟩ := hrows D hD
    let _ : NeZero D := ⟨hpos.ne'⟩
    exact sparse_grid _ _ hbound (hgr D hD)
  · rw [sparse_factor η hR, ← absorb (η := η) (ε := ε) hR]
    ring

end
end GrossCrossings.Directional.PartnerSieve.Rect
