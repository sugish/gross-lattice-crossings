import GrossCrossings.Directional.SourceMassRadius

/-!
# A diagonal contribution in every parity class

Continuity at a single point with positive value suffices. We count
the samples in a fixed small rectangle about that point. Only the
inclusion of the nonzero samples in V is used for the lower bound.
-/

open Finset Filter
namespace GrossCrossings.Directional.SourceMass

open PartnerSieve BlockUnit
open FullDFT (Vec Plane Parity sample residue point labels pack label_sum gridSample gridSet)
open CriticalDensity (detAbs)
noncomputable section

variable {φ : Plane → ℝ} {U δ t : ℝ} {ρ : Parity} {V : Finset Vec}

private def near (t δ U : ℝ) (i : ZMod 2) :=
  progression ((t-δ)*U) ((t+δ)*U) 2 i.val

private theorem near_sample (hδ : 0 < δ) (hU : 0 < U) {i : ZMod 2}
    {x : ℤ} (hx : x ∈ near t δ U i) :
    (x : ZMod 2) = i ∧ |x/U - t| < 2*δ := by
  obtain ⟨⟨hl,ht⟩,he⟩ := mem_progression.mp hx
  constructor
  · have h : (x:ZMod 2) = ((i.val:ℤ):ZMod 2) := (ZMod.intCast_eq_intCast_iff _ _ _).mpr
      (by simpa using he)
    simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using h
  rw [abs_lt]
  constructor <;> linarith only [hδ,(lt_div_iff₀ hU).mpr hl,(div_le_iff₀ hU).mpr ht]

private theorem near_card (t : ℝ) (i : ZMod 2) (h : 2 ≤ δ*U) :
    δ/2 * U ≤ ((near t δ U i).card:ℝ) := by
  have he := (abs_le.mp (progression_error
    (show (t-δ)*U ≤ (t+δ)*U by linarith) (by decide : (0:ℤ)<2) i.val)).1
  rw [show ((2:ℤ):ℝ) = 2 by norm_num] at he
  unfold near
  linarith only [h,he]

private theorem samples_lower (hδ : 0 < δ) (hU : 0 < U) (h : 2 ≤ δ*U)
    {z : Plane} {a : ℝ} (ha : 0 < a)
    (hz : ∀ y, dist y z < 2*δ → a ≤ φ y)
    (hv : ∀ v ∉ V, sample φ ρ U v = 0) :
    (δ/2)^2 * a^2 * U^2 ≤ ∑ v ∈ V, (sample φ ρ U v)^2 := by
  let W := near z.1 δ U ρ.1 ×ˢ near z.2 δ U ρ.2
  have hpos : ∀ v ∈ W, a ≤ sample φ ρ U v := by
    intro v hm
    obtain ⟨h₁,h₂⟩ := mem_product.mp hm
    obtain ⟨ha,hb⟩ := near_sample hδ hU h₁
    obtain ⟨hc,hd⟩ := near_sample hδ hU h₂
    have he : residue v = ρ := Prod.ext ha hc
    rw [sample,if_pos he]
    apply hz
    rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
    exact ⟨hb,hd⟩
  have hw : W ⊆ V := by
    intro v hm
    by_contra ht
    exact (ha.trans_le (hpos v hm)).ne' (hv v ht)
  have hc : (δ/2 * U)^2 ≤ (W.card:ℝ) := by
    rw [sq,show W = _ ×ˢ _ from rfl,card_product,Nat.cast_mul]
    exact mul_le_mul (near_card _ _ h) (near_card _ _ h) (by positivity) (by positivity)
  calc
    _ = (δ/2 * U)^2 * a^2 := by ring
    _ ≤ (W.card:ℝ)*a^2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ = ∑ _v ∈ W, a^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ v ∈ W, (sample φ ρ U v)^2 :=
      sum_le_sum fun v hm => pow_le_pow_left₀ ha.le (hpos v hm) 2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hw (fun _ _ _ => sq_nonneg _)

theorem parity_lower (hs : Continuous φ) (hp : ∀ x, 0 ≤ φ x) (hn : φ ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ R in atTop, ∀ (ρ : Parity) (V : Finset Vec),
      (∀ v ∉ V, sample φ ρ (width R) v = 0) →
      c * (width R)^2 ≤ ∑ v ∈ V, (sample φ ρ (width R) v)^2 := by
  obtain ⟨z,hz⟩ : ∃ z, 0 < φ z := by
    by_contra! hh
    exact hn (funext fun z => le_antisymm (hh z) (hp z))
  have ha := half_pos hz
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (hs.continuousAt (x := z)) (φ z/2) ha
  have hv : ∀ y, dist y z < 2*(δ/2) → φ z/2 ≤ φ y := by
    intro y hy
    have hh := hd (x := y) (by linarith)
    rw [Real.dist_eq,abs_lt] at hh
    linarith only [hh.1]
  have hδ' := half_pos hδ
  refine ⟨(δ/2/2)^2*(φ z/2)^2,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop (show (0:ℝ)<4/7 by norm_num)).eventually_ge_atTop (2/(δ/2))]
      with R hr ht
  have ht' : 2 ≤ δ/2 * width R := by
    rw [mul_comm]
    exact (div_le_iff₀ hδ').mp ht
  intro ρ V hV
  exact samples_lower hδ' (by unfold width; positivity) ht' ha hv hV

/-- One full block suffices for the diagonal bound. This comparison
is made before the Fourier transform and does not presume orthogonality
between blocks on the unit grid. -/
theorem grid_diagonal {R : ℝ} {Ω : Rect} {D : ℕ} (hD : D ∈ Ω.support R)
    (V : ℝ → Finset Vec) (φ : Plane → ℝ) (ρ : Parity) :
    (∑ v ∈ V R, (sample φ ρ (width R) v)^2) ≤
      ∑ i ∈ gridSet Ω V R D, (gridSample φ ρ R D i)^2 := by
  obtain ⟨x,hx,he⟩ := mem_image.mp hD
  have hm : flatten x ∈ fibre (Ω.blocks R) D :=
    mem_image_of_mem _ (mem_filter.mpr ⟨hx,he⟩)
  rw [gridSet,label_sum]
  exact single_le_sum (f := fun b => ∑ v ∈ V R, (gridSample φ ρ R D (pack (b,v)))^2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) hm

end
end GrossCrossings.Directional.SourceMass
