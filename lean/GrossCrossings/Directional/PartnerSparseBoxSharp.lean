import GrossCrossings.Directional.PartnerSieveMass
import GrossCrossings.Directional.PartnerScaleSharp

/-!
# Relative discrepancy in the sparse primitive box

Integer counts cannot follow row means below one half. The box itself
supplies the total multiplicity bound and the coprime partner needed
to make the denominator strictly positive on a positive-weight row.
-/

open Filter Finset

namespace GrossCrossings.Directional.PartnerSieve.Rect
open BlockUnit PartnerScale CriticalDensity

noncomputable section

private theorem prog_upper {x y R L : ℝ} (h : x < y) (hl : 1 ≤ L) (v : ℤ) :
    (#(progression (R+x*L) (R+y*L) 2 v) : ℝ) ≤ ((y-x)/2+1)*L := by
  have hp : 0 ≤ L := zero_le_one.trans hl
  have he := (abs_le.mp (progression_error
    (add_le_add_right (mul_le_mul_of_nonneg_right h.le hp) R) (by decide : (0:ℤ)<2) v)).2
  norm_num at he
  linarith only [he,hl]

def boxUpper (Ω : Rect) :=
  ((Ω.a₁-Ω.a₀)/2+1) * ((Ω.b₁-Ω.b₀)/2+1) * ((Ω.u₁-Ω.u₀)/2+1)

/-- Bound the first moment by counting all three parity progressions,
including nonprimitive triples. -/
theorem mult_upper (Ω : Rect) {R : ℝ} (hr : 1 ≤ R) :
    (∑ E ∈ Ω.support R, (Ω.mult R E : ℝ)) ≤ Ω.boxUpper * T R := by
  have hs : 1 ≤ side R := Real.one_le_rpow hr (by norm_num)
  have hu : 1 ≤ width R := Real.one_le_rpow hr (by norm_num)
  have ha := prog_upper (R := R) Ω.ha hs 0
  have hb := prog_upper (R := R) Ω.hb hs 0
  have hz := prog_upper (R := 0) Ω.hu hu 1
  simp only [zero_add] at hz
  have he : (Ω.blocks R).card = ∑ E ∈ Ω.support R, Ω.mult R E :=
    card_eq_sum_card_fiberwise (f := detAbs) (fun _ hc => mem_image_of_mem _ hc)
  rw [← Nat.cast_sum, ← he]
  unfold blocks
  refine (Nat.cast_le.mpr (card_filter_le _ _)).trans ?_
  rw [card_product, pairs, card_product, Nat.cast_mul, Nat.cast_mul,
    ← sides_width (zero_lt_one.trans_le hr)]
  have hp := mul_le_mul ha hb (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans ha)
  refine (mul_le_mul hp hz (Nat.cast_nonneg _) ((by positivity : (0:ℝ) ≤
    (#(diag Ω.a₀ Ω.a₁ R):ℝ) * (#(diag Ω.b₀ Ω.b₁ R):ℝ)).trans hp)).trans_eq ?_
  unfold boxUpper
  ring

/-- Every source row eventually has an admissible positive partner
minor. This statement makes no requirement on its gap. -/
theorem sparse_partner (Ω : Rect) :
    ∀ᶠ R in atTop, ∀ D ∈ Ω.support R,
      ∃ E ∈ Ω.support R, 0 < E ∧ D.Coprime E ∧ 0 < Ω.mult R E := by
  filter_upwards [eventually_gt_atTop (1:ℝ), Ω.mass, Ω.box.rows] with R hr hm hrows
  have ht : 0 < T R := by rw [T_eq (zero_lt_one.trans hr)]; positivity
  intro D hD
  have hp := pos_of_mul_pos_right ((mul_pos Ω.massConst_pos ht).trans_le
    (hm D hD)) (Real.log_pos hr).le
  unfold coprimeMass at hp
  obtain ⟨E,he,hne⟩ := exists_ne_zero_of_sum_ne_zero hp.ne'
  obtain ⟨hE,hcop⟩ := mem_filter.mp he
  exact ⟨E,hE,(hrows E hE).1,hcop,Nat.pos_of_ne_zero
    (fun hz => hne (by rw [hz,Nat.cast_zero]))⟩

/-- Below one seventh the sharp relative error is eventually at least
one for any nonnegative weights of positive total mass. -/
theorem sparse_relative (Ω : Rect) {η a b : ℝ} (hη : η < 1 / 7) (hab : a < b)
    (w : ℝ → ℕ → ℕ → ℝ)
    (hw : ∀ᶠ R in atTop, ∀ D ∈ Ω.support R, ∀ j ∈ range D, 0 ≤ w R D j)
    (htotal : ∀ᶠ R in atTop, 0 < total (Ω.support R) (w R)) :
    ∀ᶠ R in atTop, 1 ≤ PartnerIncidence.relativeError
      (Ω.support R) (Ω.mult R) a b (X η R) (w R) := by
  have hc : 0 < max (b-a) Ω.boxUpper := (sub_pos.mpr hab).trans_le (le_max_left _ _)
  refine relativeError_K_ge_one hη hc Ω.support Ω.mult w (X η) Ω.box ?_
  filter_upwards [eventually_gt_atTop (1:ℝ), Ω.sparse_partner, hw, htotal]
    with R hr hpartner hn hp
  have hR := zero_lt_one.trans hr
  have hx : 0 < X η R := by unfold X; positivity
  have ht : 0 < T R := by rw [T_eq hR]; positivity
  refine ⟨hn, mul_pos (sub_pos.mpr hab) hx,
    mul_le_mul_of_nonneg_right (le_max_left _ _) hx.le,
    (Ω.mult_upper hr.le).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ht.le), ?_⟩
  unfold total at hp
  obtain ⟨D,hD,hrow⟩ := exists_ne_zero_of_sum_ne_zero hp.ne'
  obtain ⟨j,hj,hj'⟩ := exists_ne_zero_of_sum_ne_zero hrow
  exact ⟨D,hD,j,hj,lt_of_le_of_ne (hn D hD j hj) (Ne.symm hj'),hpartner D hD⟩

end
end GrossCrossings.Directional.PartnerSieve.Rect
