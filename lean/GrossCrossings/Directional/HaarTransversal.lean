import GrossCrossings.Directional.HaarUnfold
import Mathlib.GroupTheory.Coset.Basic

/-!
# Unfolding between two right fundamental domains

Neither subgroup needs to be normal. The smaller subgroup can have
infinite index, its domain can have infinite volume, and the two domains
are only required to be null measurable and fundamental almost everywhere.
-/

noncomputable section

namespace GrossCrossings.Directional.HaarTransversal

open MeasureTheory Filter HaarUnfold
open scoped Pointwise ENNReal

/-- A countable action hits a fundamental domain exactly once almost
everywhere. No measurable choice of the translating element is needed. -/
theorem one_hit {A B : Type*} [Group B] [Countable B] [MulAction B A]
    [MeasurableSpace A] {μ : Measure A} {T : Set A} (ht : IsFundamentalDomain B T μ) :
    ∀ᵐ x ∂μ, ∃! b : B, b • x ∈ T := by
  have h (i j : B) : ∀ᵐ x ∂μ, i • x ∈ T → j • x ∈ T → i = j := by
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ _ => hij
    have hd : μ ((i⁻¹ • T) ∩ (j⁻¹ • T)) = 0 :=
      (ht.aedisjoint (show i⁻¹ ≠ j⁻¹ from fun e => hij (inv_injective e))).eq
    have hz : ∀ᵐ x ∂μ, x ∉ (i⁻¹ • T) ∩ (j⁻¹ • T) := by
      simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using hd
    filter_upwards [hz] with x hx hi hj
    exact (hx ⟨Set.mem_inv_smul_set_iff.mpr hi, Set.mem_inv_smul_set_iff.mpr hj⟩).elim
  filter_upwards [ht.ae_covers,ae_all_iff.mpr (fun i => ae_all_iff.mpr (h i))] with x hx hx'
  obtain ⟨i,hi⟩ := hx
  exact ⟨i,hi,fun j hj => hx' j i hj hi⟩

section Groups

variable {A : Type*} [Group A] {K : Subgroup A} {H : Subgroup K}

/-- Write each change of basis once as a chosen coset representative
followed by a change of basis in its stabilizer. -/
def parts (H : Subgroup K) : (K ⧸ H) × H ≃ K := by
  let p : (K ⧸ H) × H → K := fun z => z.1.out * z.2.val
  have hp (z : (K ⧸ H) × H) : (p z : K ⧸ H) = z.1 :=
    (QuotientGroup.mk_mul_of_mem _ z.2.property).trans (Quotient.out_eq' _)
  refine Equiv.ofBijective p ⟨?_,?_⟩
  · rintro ⟨c,i⟩ ⟨d,j⟩ he
    have hc : c = d := (hp (c,i)).symm.trans ((congrArg QuotientGroup.mk he).trans (hp (d,j)))
    subst d
    have hij : i = j := Subtype.ext (mul_left_cancel (show c.out * i.val = c.out * j.val from he))
    rw [hij]
  intro k
  let c : K ⧸ H := k
  have hm : c.out⁻¹ * k ∈ H := QuotientGroup.eq.mp (Quotient.out_eq' c)
  exact ⟨(c,⟨_,hm⟩),mul_inv_cancel_left _ _⟩

theorem decompose (H : Subgroup K) (f : A → ℝ≥0∞) (g : A) :
    (∑' γ : K.op, f (γ • g)) =
      ∑' c : K ⧸ H, ∑' h : H, f (g * c.out.val * h.val.val) := by
  let e := (parts H).trans K.equivOp
  rw [← e.tsum_eq (fun γ => f (γ • g)), ENNReal.tsum_prod']
  apply tsum_congr
  intro c
  apply tsum_congr
  intro h
  change f (g * (c.out.val * h.val.val)) = _
  rw [mul_assoc]

variable [MeasurableSpace A] {μ : Measure A} {D T : Set A} {f : A → ℝ≥0∞}

/-- The indicator of the smaller domain turns its orbit sum into
a single copy of the right-invariant function, even for infinite values. -/
theorem collapse [Countable K]
    (ht : IsFundamentalDomain (H.map K.subtype).op T μ)
    (hi : ∀ (g : A) (h : H), f (g * h.val.val) = f g) :
    ∀ᵐ g ∂μ, (∑' h : H, T.indicator f (g * h.val.val)) = f g := by
  let e := (H.equivMapOfInjective K.subtype Subtype.val_injective).toEquiv.trans
    (H.map K.subtype).equivOp
  have : Countable (H.map K.subtype).op := Countable.of_equiv H e
  filter_upwards [one_hit ht] with g hg
  obtain ⟨w,hw,hw'⟩ := hg
  obtain ⟨k,rfl⟩ := e.surjective w
  have hk : g * k.val.val ∈ T := hw
  rw [tsum_eq_single k,Set.indicator_of_mem hk,hi]
  intro h hne
  exact Set.indicator_of_notMem (fun hh => hne (e.injective (hw' (e h) hh))) _

/-- Right unfolding from a subgroup domain to a larger group domain. -/
theorem subgroup_average [MeasurableMul A] [μ.IsMulRightInvariant] [Countable K]
    (hD : IsFundamentalDomain K.op D μ)
    (ht : IsFundamentalDomain (H.map K.subtype).op T μ)
    (hf : Measurable f) (hi : ∀ (g : A) (h : H), f (g * h.val.val) = f g) :
    (∫⁻ g in T, f g ∂μ) = ∫⁻ g in D, ∑' c : K ⧸ H, f (g * c.out.val) ∂μ := by
  have : Countable (K ⧸ H) := (QuotientGroup.mk_surjective (s := H)).countable
  have ha := hf.aemeasurable.indicator₀ ht.nullMeasurableSet
  have hb (γ : K.op) : AEMeasurable (fun g => T.indicator f (γ • g)) (μ.restrict D) :=
    (ha.comp_quasiMeasurePreserving (measurePreserving_smul γ μ).quasiMeasurePreserving).restrict
  rw [← lintegral_indicator₀ ht.nullMeasurableSet, hD.lintegral_eq_tsum'' (T.indicator f),
    ← lintegral_tsum hb]
  have hc (c : K ⧸ H) : ∀ᵐ g ∂μ,
      (∑' h : H, T.indicator f (g * c.out.val * h.val.val)) = f (g * c.out.val) :=
    (tendsto_smul_ae μ (K.equivOp c.out)).eventually (collapse ht hi)
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr hc)] with g hg
  rw [decompose H]
  exact tsum_congr hg

end Groups

/-- For the integral change-of-basis group the countability hypothesis
comes from its actual integer entries. -/
theorem integral_changes {n : ℕ} [MeasurableSpace (G n)] [BorelSpace (G n)]
    {μ : Measure (G n)} [μ.IsMulRightInvariant] {D T : Set (G n)}
    {H : Subgroup (Γ n)} {f : G n → ℝ≥0∞}
    (hD : IsFundamentalDomain (Γ n).op D μ)
    (ht : IsFundamentalDomain (H.map (Γ n).subtype).op T μ)
    (hf : Measurable f) (hi : ∀ (g : G n) (h : H), f (g * h.val.val) = f g) :
    (∫⁻ g in T, f g ∂μ) = ∫⁻ g in D, ∑' c : Γ n ⧸ H, f (g * c.out.val) ∂μ := by
  have : Countable (Γ n) := countable_group n
  exact subgroup_average hD ht hf hi

end GrossCrossings.Directional.HaarTransversal
