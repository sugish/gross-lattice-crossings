import GrossCrossings.Directional.SourceMassExclude

/-!
# An inner source patch in any open box

The patch avoids the two exceptional planes. Sifting and removing
exceptional fibres selects determinants, never individual summands
of a determinant that contributes to the lower bound.
-/

open Finset Filter
namespace GrossCrossings.Directional.SourceMass
open PartnerSieve CriticalDensity BlockUnit
open PartnerScale (T)

noncomputable section

structure Patch (Ω χ : Rect) : Prop where
  a : Ω.a₀ ≤ χ.a₀ ∧ χ.a₁ ≤ Ω.a₁
  b : Ω.b₀ ≤ χ.b₀ ∧ χ.b₁ ≤ Ω.b₁
  u : Ω.u₀ ≤ χ.u₀ ∧ χ.u₁ ≤ Ω.u₁
  off : χ.a₁ ≤ χ.b₀ ∨ χ.b₁ ≤ χ.a₀
  away : 0 < χ.u₀ ∨ χ.u₁ < 0

theorem patch_exists (Ω : Rect) : ∃ χ : Rect, Patch Ω χ := by
  have hab : ∃ a b : ℝ, Ω.a₀ < a ∧ a ≤ Ω.a₁ ∧ Ω.b₀ ≤ b ∧ b < Ω.b₁ ∧
      (a ≤ b ∨ Ω.b₁ ≤ Ω.a₀) := by
    rcases lt_or_ge Ω.a₀ Ω.b₁ with h | h
    · obtain ⟨a,h₁,h₂⟩ := exists_between (lt_min Ω.ha h)
      obtain ⟨b,h₃,h₄⟩ := exists_between (max_lt Ω.hb (lt_min_iff.mp h₂).2)
      exact ⟨a,b,h₁,(lt_min_iff.mp h₂).1.le,(max_lt_iff.mp h₃).1.le,h₄,
        Or.inl (max_lt_iff.mp h₃).2.le⟩
    exact ⟨Ω.a₁,Ω.b₀,Ω.ha,le_rfl,le_rfl,Ω.hb,Or.inr h⟩
  have ht : ∃ u v : ℝ, Ω.u₀ ≤ u ∧ v ≤ Ω.u₁ ∧ u < v ∧ (0 < u ∨ v < 0) := by
    rcases lt_or_ge 0 Ω.u₁ with h | h
    · obtain ⟨u,h₁,h₂⟩ := exists_between (max_lt Ω.hu h)
      exact ⟨u,Ω.u₁,(max_lt_iff.mp h₁).1.le,le_rfl,h₂,Or.inl (max_lt_iff.mp h₁).2⟩
    obtain ⟨v,h₁,h₂⟩ := exists_between Ω.hu
    exact ⟨Ω.u₀,v,le_rfl,h₂.le,h₁,Or.inr (h₂.trans_le h)⟩
  obtain ⟨a,b,h₁,h₂,h₃,h₄,h₅⟩ := hab
  obtain ⟨u,v,h₆,h₇,h₈,h₉⟩ := ht
  exact ⟨⟨Ω.a₀,a,b,Ω.b₁,u,v,h₁,h₄,h₈⟩,⟨le_rfl,h₂⟩,⟨h₃,le_rfl⟩,⟨h₆,h₇⟩,h₅,h₉⟩

variable {Ω χ : Rect}

private theorem substep {l r s t : ℝ} {m v : ℤ}
    (ha : l ≤ s) (hb : t ≤ r) : progression s t m v ⊆ progression l r m v := by
  intro x hx
  obtain ⟨⟨hl,ht⟩,he⟩ := mem_progression.mp hx
  exact mem_progression.mpr ⟨⟨ha.trans_lt hl,ht.trans hb⟩,he⟩

theorem Patch.sub (h : Patch Ω χ) {R : ℝ} (hr : 0 < R) : χ.blocks R ⊆ Ω.blocks R := by
  have hs : 0 ≤ side R := by unfold side; positivity
  have hw : 0 ≤ width R := by unfold width; positivity
  intro x hx
  obtain ⟨hm,he⟩ := mem_filter.mp hx
  obtain ⟨ha,hu⟩ := mem_product.mp hm
  obtain ⟨ha,hb⟩ := mem_product.mp ha
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨?_,?_⟩,?_⟩,he⟩
  · exact substep (add_le_add_right (mul_le_mul_of_nonneg_right h.a.1 hs) R)
      (add_le_add_right (mul_le_mul_of_nonneg_right h.a.2 hs) R) ha
  · exact substep (add_le_add_right (mul_le_mul_of_nonneg_right h.b.1 hs) R)
      (add_le_add_right (mul_le_mul_of_nonneg_right h.b.2 hs) R) hb
  exact substep (mul_le_mul_of_nonneg_right h.u.1 hw) (mul_le_mul_of_nonneg_right h.u.2 hw) hu

theorem Patch.distinct (h : Patch Ω χ) {R : ℝ} (hr : 0 < R) {x : Block}
    (hx : x ∈ χ.blocks R) : x.1.1 ≠ x.1.2 := by
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_product.mp (mem_filter.mp hx).1).1
  obtain ⟨ha₀,ha₁⟩ := (mem_progression.mp ha).1
  obtain ⟨hb₀,hb₁⟩ := (mem_progression.mp hb).1
  have hs : 0 ≤ side R := by unfold side; positivity
  intro he
  rw [he] at ha₀ ha₁
  rcases h.off with h | h
  · linarith only [ha₁,hb₀,mul_le_mul_of_nonneg_right h hs]
  linarith only [ha₀,hb₁,mul_le_mul_of_nonneg_right h hs]

theorem Patch.shear (h : Patch Ω χ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ R : ℝ, 0 < R → ∀ x ∈ χ.blocks R, δ * width R ≤ |(x.2:ℝ)| := by
  rcases h.away with ha | ha
  · refine ⟨χ.u₀,ha,?_⟩
    intro R _ x hx
    exact ((mem_progression.mp (mem_product.mp (mem_filter.mp hx).1).2).1.1).le.trans
      (le_abs_self _)
  refine ⟨-χ.u₁,neg_pos.mpr ha,?_⟩
  intro R _ x hx
  rw [neg_mul]
  exact (neg_le_neg (mem_progression.mp (mem_product.mp (mem_filter.mp hx).1).2).1.2).trans
    (neg_le_abs _)

def rows (Ω χ : Rect) (R : ℝ) :=
  (sifted χ R \ excluded (Ω.blocks R)).image detAbs

theorem rows_lower (h : Patch Ω χ) :
    ∀ᶠ R in atTop, χ.massConst / 8 * T R ≤ Real.log R * ((rows Ω χ R).card:ℝ) := by
  filter_upwards [eventually_gt_atTop (1:ℝ),narrow Ω,sifted_lower χ,
    excluded_small Ω (half_pos χ.massConst_pos)] with R hr hn hs he
  have hi : sifted χ R ⊆ Ω.blocks R :=
    Subset.trans (filter_subset _ _) (h.sub (zero_lt_one.trans hr))
  have hq : ((sifted χ R).card:ℝ) ≤
      ((excluded (Ω.blocks R)).card:ℝ) + (rows Ω χ R).card * 4 := by
    unfold rows
    exact_mod_cast image_lower hn hi
  linarith only [hs,he,mul_le_mul_of_nonneg_left hq (Real.log_pos hr).le]

theorem rows_subset (h : Patch Ω χ) {R : ℝ} (hr : 0 < R) : rows Ω χ R ⊆ Ω.support R := by
  intro D hD
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hD
  exact mem_image_of_mem _ (h.sub hr (mem_filter.mp (mem_sdiff.mp hx).1).1)

theorem rows_reciprocal (h : Patch Ω χ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ D ∈ rows Ω χ R, reciprocal D ≤ ε := by
  filter_upwards [eventually_gt_atTop (0:ℝ),reciprocal_small hε,Ω.box.rows] with R hr hp hb
  intro D hd
  have hi := rows_subset h hr hd
  refine hp _ (hb _ hi).2 (Ω.support_odd hi) ?_
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
  have hh := mem_filter.mp (mem_sdiff.mp hx).1
  exact hh.2

end
end GrossCrossings.Directional.SourceMass
