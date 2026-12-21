import ZeroCountBridge

/-!
# Genuine nonzero residues at arbitrarily high ordinates
We keep the quantifiers on the dyadic statement. In particular neither a
single low zero nor a numerical isolation interval is needed.
-/
noncomputable section
namespace Survival
open Filter Topology GrossTail24 GrossProjection24 GrossSeries24
open ResidueCount Multiplicity24 ZeroCountBridge

def Many : Prop :=
  ∃ k > (0:ℝ), ∀ᶠ T : ℝ in atTop, k*T / Real.log T ≤ ((surviving T).card : ℝ)

theorem dyadic (h : Many) :
    ∀ᶠ T : ℝ in atTop, ∃ t ∈ Height24.heights T, b t ≠ 0 := by
  obtain ⟨k,hk,hk'⟩ := h
  filter_upwards [hk', eventually_gt_atTop (1:ℝ)] with T hc hl
  have hn : 0 < k*T / Real.log T := div_pos (mul_pos hk (by linarith)) (Real.log_pos hl)
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp (hn.trans_le hc))
  exact ⟨t,Finset.mem_filter.mp ht⟩

theorem high (h : Many) (H : ℝ) :
    ∃ t > H, b t ≠ 0 ∧ point t ∈ unequal ∧
      Tendsto (fun s => (s - point t) * four regular s) (𝓝[≠] (point t)) (𝓝 (b t)) := by
  obtain ⟨T, ⟨t,ht,hb⟩,hT⟩ := ((dyadic h).and (eventually_gt_atTop H)).exists
  exact ⟨t, hT.trans (Height24.range ht).1, hb,
    projection (by norm_num) (by norm_num) hb, fourResidue _ (point_ne t)⟩

theorem infinite (h : Many) : unequal.Infinite := by
  intro hf
  obtain ⟨H,hH⟩ := (hf.image Complex.im).bddAbove
  obtain ⟨t,ht,_,hmem,_⟩ := high h H
  have hu : (point t).im ≤ H := hH (Set.mem_image_of_mem _ hmem)
  exact (not_le.mpr ht) (by simpa using hu)

theorem exact_theta (h : Many) : sSup (Complex.re '' unequal) = 1/2 :=
  theta (infinite h).nonempty

end Survival
end
#print axioms Survival.high
#print axioms Survival.infinite
#print axioms Survival.exact_theta
