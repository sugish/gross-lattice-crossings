import GrossCrossings.Directional.LawShort

/-!
# Finite labels for the short-axis comparison

The common axis d is fixed below 300. The integers k, W, b, v, u
are bounded independently of p. The determinant fixes the remaining
coefficient c, and the admissibility test on labels uses only p mod d.
The primitive counts of the resulting matrices can still depend on p.
-/

namespace GrossCrossings.Directional.LongAxis

/-- A label records the first binary block and the two gluing entries. -/
abbrev ShortLabel := ℤ × ℤ × ℤ × ℤ × ℤ

def labelBox : Set ShortLabel :=
  Set.Icc 1 9 ×ˢ (Set.Icc 0 9 ×ˢ (Set.Icc 1 75 ×ˢ (Set.Icc (-13) 9 ×ˢ Set.Icc (-79) 4)))

theorem labelBox_finite : labelBox.Finite :=
  (Set.finite_Icc _ _).prod ((Set.finite_Icc _ _).prod ((Set.finite_Icc _ _).prod
    ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _))))

def fits (r d : ℤ) : ShortLabel → Prop
  | (k,W,b,v,u) =>
    d = 4*k*b-W^2 ∧ 0 < k ∧ k ≤ b ∧ 0 ≤ W ∧ W ≤ k ∧
    0 ≤ W*v-2*k*u ∧ 2*(W*v-2*k*u) ≤ d ∧
    4*(W*u-2*b*v)^2 ≤ d^2 ∧ d ∣ r+k*u^2-W*u*v+b*v^2

def labels (r d : ℤ) := labelBox ∩ {z : ShortLabel | fits r d z}

theorem labels_finite (r d : ℤ) : (labels r d).Finite :=
  labelBox_finite.subset fun _ h => h.1

def complete (p : ℕ) (d : ℤ) : ShortLabel → Mat
  | (k,W,b,v,u) => polar (((p:ℤ)+k*u^2-W*u*v+b*v^2)/d) k W b v u

variable {p : ℕ} {d k W b v u : ℤ} {M : Mat}

/-- Invert the two centered linear forms. The determinant is d. -/
private theorem small_glue (hd : 0 < d) (he : d = 4*k*b-W^2)
    (hk : 0 < k) (hb : k ≤ b) (hW : 0 ≤ W)
    (ht : 0 ≤ W*v-2*k*u) (hu : 2*(W*v-2*k*u) ≤ d)
    (hr : 4*(W*u-2*b*v)^2 ≤ d^2) :
    -(2*k+W) ≤ 2*v ∧ v ≤ k ∧ -(2*b+W) ≤ 2*u ∧ 2*u ≤ W := by
  have hr₁ : -d ≤ 2*(W*u-2*b*v) := by
    by_contra! h
    nlinarith only [hr,hd,h]
  have hr₂ : 2*(W*u-2*b*v) ≤ d := by
    by_contra! h
    nlinarith only [hr,hd,h]
  have hb₀ := hk.le.trans hb
  have hv := congrArg (fun y : ℤ => v*y) he
  have he' := congrArg (fun y : ℤ => u*y) he
  refine ⟨?_,?_,?_,?_⟩ <;> apply le_of_mul_le_mul_left _ hd
  · linarith only [hv,mul_le_mul_of_nonneg_left hr₂ hk.le,mul_le_mul_of_nonneg_left hu hW]
  · linarith only [hv,mul_le_mul_of_nonneg_left hr₁ hk.le,mul_nonneg hW ht]
  · linarith only [he',mul_le_mul_of_nonneg_left hr₂ hW,mul_le_mul_of_nonneg_left hu hb₀]
  · linarith only [he',mul_le_mul_of_nonneg_left hr₁ hW,mul_nonneg hb₀ ht]

theorem fits.in_box {r : ℤ} {z : ShortLabel} (h : fits r d z) (hd : 3 ≤ d)
    (hd' : d < 300) : z ∈ labelBox := by
  obtain ⟨k,W,b,v,u⟩ := z
  obtain ⟨he,hk,hb,hw,hw',ht,hu,hr,_⟩ := h
  have hsq := pow_le_pow_left₀ hw hw' 2
  have hkb := mul_le_mul_of_nonneg_left hb hk.le
  have hkk : 3*k^2 ≤ d := by linarith only [he,hkb,hsq]
  have hk9 : k ≤ 9 := by
    by_contra! h
    have : 10 ≤ k := by omega
    nlinarith only [hkk,hd',this]
  have hb75 : b ≤ 75 := by
    by_cases h : k = 1
    · subst k
      linarith only [he,hd',hsq]
    · have h₂ : 2 ≤ k := by omega
      have h' : 6*b ≤ d := by
        linarith only [he,hkb,hsq,mul_le_mul_of_nonneg_right h₂ (hk.le.trans hb)]
      omega
  obtain ⟨hv,hv',hu₀,hu'⟩ := small_glue (by omega) he hk hb hw ht hu hr
  simp only [labelBox,Set.mem_prod,Set.mem_Icc]
  omega

/-- The box check and the unit-residue test together give exactly the
model set, without assuming distinctness of the resulting lattices. -/
theorem models_iff_labels (hd : 3 ≤ d) (hd' : d < 300) :
    ShortModel p d M ↔ ∃ z ∈ labels ((p:ℤ)%d) d, M = complete p d z := by
  have hp := Int.emod_add_mul_ediv (p:ℤ) d
  constructor
  · rintro ⟨c,k,W,b,v,u,rfl,he,hk,hb,hw,hw',ht,hu,hr,hc⟩
    have h : fits ((p:ℤ)%d) d (k,W,b,v,u) :=
      ⟨he,hk,hb,hw,hw',ht,hu,hr,c-(p:ℤ)/d,by linarith only [hc,hp]⟩
    refine ⟨(k,W,b,v,u),⟨h.in_box hd hd',h⟩,?_⟩
    have ec : ((p:ℤ)+k*u^2-W*u*v+b*v^2)/d = c := by
      apply mul_left_cancel₀ (by omega : d ≠ 0)
      exact (Int.mul_ediv_cancel' (show d ∣ (p:ℤ)+k*u^2-W*u*v+b*v^2 from ⟨c,hc.symm⟩)).trans hc.symm
    rw [complete,ec]
  · rintro ⟨⟨k,W,b,v,u⟩,⟨_,h⟩,rfl⟩
    obtain ⟨he,hk,hb,hw,hw',ht,hu,hr,c,hc⟩ := h
    have hdiv : d ∣ (p:ℤ)+k*u^2-W*u*v+b*v^2 :=
      ⟨c+(p:ℤ)/d,by linarith only [hc,hp]⟩
    rw [complete]
    exact ⟨_,k,W,b,v,u,rfl,he,hk,hb,hw,hw',ht,hu,hr,Int.mul_ediv_cancel' hdiv⟩

/-- The realized matrices are an image of a finite label set. -/
theorem models_finite (p : ℕ) (hd : 3 ≤ d) (hd' : d < 300) :
    Set.Finite {M : Mat | ShortModel p d M} := by
  refine ((labels_finite ((p:ℤ)%d) d).image (complete p d)).subset ?_
  intro M hM
  obtain ⟨z,hz,rfl⟩ := (models_iff_labels hd hd').mp hM
  exact ⟨z,hz,rfl⟩

end GrossCrossings.Directional.LongAxis

#print axioms GrossCrossings.Directional.LongAxis.models_iff_labels
#print axioms GrossCrossings.Directional.LongAxis.models_finite
