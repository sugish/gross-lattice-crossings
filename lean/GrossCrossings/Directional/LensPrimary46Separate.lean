import GrossCrossings.Directional.LensAddition44
import GrossCrossings.Directional.LensMixed44

/-! # Simultaneous separation that preserves the germs at north

A term survives only where its distance to north is strictly smaller than
every competitor's. The taper is zero on a neighbourhood of its own north
locus and one at every tie. No choices of neighbourhoods are needed.
-/

noncomputable section

namespace GrossCrossings.Directional.LensPrimary46

open LensSphere31 LensNormalize39 LensBased44 LensProductDomain43 LensBinary44
open Filter Topology

variable {n : ℕ}

private theorem south_self (t : unitInterval) :
    normalize (interp ((0 : E n),-1) (0,-1) t) = (0,-1) := by
  rw [interp, ← add_smul, sub_add_cancel, one_smul]
  exact normalize_of_unit (by simp [normSq])

private theorem never_north (z : E n × ℝ) (hz : normSq z = 1) (hne : z ≠ (0,1))
    (t : unitInterval) : normalize (interp z (0,-1) t) ≠ (0,1) := by
  have hi := interp_ne_zero hz (show normSq ((0 : E n),-1) = 1 by simp [normSq])
    (by simpa using hne) t
  intro h
  have hc : 0 < (Real.sqrt (normSq (interp z (0,-1) t)))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (normSq_pos hi))
  have he := congrArg Prod.fst h
  change (Real.sqrt (normSq (interp z (0,-1) t)))⁻¹ • (interp z (0,-1) t).1 = 0 at he
  have h₀ := (smul_eq_zero.mp he).resolve_left hc.ne'
  simp only [interp, Prod.fst_add, Prod.smul_fst, smul_zero, add_zero, smul_eq_zero] at h₀
  have hS : ((0 : E n), (-1 : ℝ)) ≠ (0,1) := by norm_num
  rcases h₀ with ht | hu
  · have ht' : t = 1 := Subtype.ext (sub_eq_zero.mp ht).symm
    rw [ht', interp_one, normalize_of_unit (by simp [normSq])] at h
    exact hS h
  · have hs : z.2 ≠ 1 := fun he => hne (Prod.ext hu he)
    simp only [normSq, hu, norm_zero] at hz
    have hm : z.2 = -1 := by
      by_contra h'
      exact mul_ne_zero (sub_ne_zero.mpr hs) (sub_ne_zero.mpr h') (by nlinarith)
    rw [show z = (0,-1) from Prod.ext hu hm, south_self] at h
    exact hS h

variable {p N k s : ℕ} [Fintype (C p)]

private theorem taper (f : Rep p N k n s) (a : B p N k → unitInterval) (ha : Continuous a)
    (hL : ∀ (g : C p) x, a (g • x) = a x) (hR : ∀ g x, a (right g x) = a x)
    (h₀ : ∀ x, f.val x = (0,1) → ∀ᶠ y in 𝓝 x, a y = 0) :
    ∃ g : Rep p N k n s, Rel f g ∧ (∀ x, g.val x = (0,1) ↔ f.val x = (0,1)) ∧
      (∀ x, f.val x = (0,1) → ∀ᶠ y in 𝓝 x, g.val y = f.val y) ∧
      ∀ x, a x = 1 → g.val x = (0,-1) := by
  let V (z : B p N k × unitInterval) := interp (f.val z.1) (0,-1) (z.2 * a z.1)
  let H (z : B p N k × unitInterval) := normalize (V z)
  have hc : Continuous V := by
    have ht : Continuous fun z : B p N k × unitInterval => ((z.2 * a z.1 : unitInterval) : ℝ) :=
      (continuous_subtype_val.comp continuous_snd).mul (continuous_subtype_val.comp (ha.comp continuous_fst))
    exact ((continuous_const.sub ht).smul (f.cont.comp continuous_fst)).add (ht.smul continuous_const)
  have hv (z) : V z ≠ 0 := by
    by_cases h : f.val z.1 = (0,1)
    · have ha' := (h₀ z.1 h).self_of_nhds
      simp [V,ha',h]
    · exact interp_ne_zero (f.unit z.1) (by simp [normSq]) (by simpa using h) _
  have hH : Continuous H := continuous_normalize hc hv
  have hu (z) : normSq (H z) = 1 := normSq_normalize (hv z)
  have hl (g : C p) x t : H (g • x,t) = H (x,t) := by simp only [H,V,f.left,hL]
  have hr (g : C p) x t : H (right g x,t) = H (x,t) := by simp only [H,V,f.rightInv,hR]
  have hs (x) (hx : x ∈ LensMixed44.lower p N k s) (t) : H (x,t) = (0,-1) := by
    simp only [H,V,f.low x hx,south_self]
  let g : Rep p N k n s :=
    ⟨fun x => H (x,1),hH.comp (continuous_id.prodMk continuous_const),
      fun x => hu (x,1),fun b x => hl b x 1,fun b x => hr b x 1,fun x hx => hs x hx 1⟩
  have zero (x t) (hx : a x = 0) : H (x,t) = f.val x := by
    simp only [H,V,hx,mul_zero,interp_zero,normalize_of_unit (f.unit x)]
  refine ⟨g,⟨H,hH,hu,hl,hr,?_,fun _ => rfl,hs⟩,?_,?_,?_⟩
  · intro x
    simp only [H,V,zero_mul,interp_zero,normalize_of_unit (f.unit x)]
  · intro x
    exact ⟨fun he => Classical.byContradiction fun hx => never_north _ (f.unit x) hx _ he,
      fun hx => (zero x 1 (h₀ x hx).self_of_nhds).trans hx⟩
  · intro x hx
    exact (h₀ x hx).mono fun y hy => zero y 1 hy
  · intro x hx
    change H (x,1) = _
    simp only [H,V,hx,one_mul,interp_one]
    exact normalize_of_unit (by simp [normSq])

variable {ι : Type*} [Fintype ι]

/-- Separate all terms at once, without moving any germ at north. -/
theorem separate (F : ι → Rep p N k n s)
    (hu : ∀ x i j, (F i).val x = (0,1) → (F j).val x = (0,1) → i = j) :
    ∃ G : ι → Rep p N k n s, (∀ i, Rel (F i) (G i)) ∧
      (∀ i x, (G i).val x = (0,1) ↔ (F i).val x = (0,1)) ∧
      (∀ i x, (F i).val x = (0,1) → (G i).val =ᶠ[𝓝 x] (F i).val) ∧
      ∀ i j, i ≠ j → Apart (G i) (G j) := by
  classical
  let d (i : ι) (x : B p N k) := ‖(F i).val x - (0,1)‖
  have hc i : Continuous (d i) := ((F i).cont.sub continuous_const).norm
  have hd i x : d i x = 0 ↔ (F i).val x = (0,1) := norm_eq_zero.trans sub_eq_zero
  have hn i x : 0 ≤ d i x := norm_nonneg _
  have term (i : ι) : ∃ g : Rep p N k n s, Rel (F i) g ∧
      (∀ x, g.val x = (0,1) ↔ (F i).val x = (0,1)) ∧
      (∀ x, (F i).val x = (0,1) → g.val =ᶠ[𝓝 x] (F i).val) ∧
      ∀ x j, j ≠ i → d j x ≤ d i x → g.val x = (0,-1) := by
    let w (x : B p N k) := ∏ j ∈ Finset.univ.erase i, max (d j x - d i x) 0
    have hw : Continuous w := continuous_finsetProd _ fun j _ =>
      ((hc j).sub (hc i)).max continuous_const
    have hw₀ (x) : 0 ≤ w x := Finset.prod_nonneg fun _ _ => le_max_right _ _
    have hw₁ (x) (hx : d i x = 0) : 0 < w x := by
      apply Finset.prod_pos
      intro j hj
      have hne : d j x ≠ 0 := fun h =>
        (Finset.mem_erase.mp hj).1 (hu x j i ((hd j x).mp h) ((hd i x).mp hx))
      rw [hx,sub_zero]
      exact lt_of_lt_of_le (lt_of_le_of_ne (hn j x) hne.symm) (le_max_left _ _)
    have hp (x) : 0 < d i x + w x := by
      rcases (hn i x).eq_or_lt with h|h
      · exact add_pos_of_nonneg_of_pos (hn i x) (hw₁ x h.symm)
      exact add_pos_of_pos_of_nonneg h (hw₀ x)
    let a (x : B p N k) : unitInterval :=
      ⟨max ((d i x - w x) / (d i x + w x)) 0, le_max_right _ _,
        max_le (div_le_one_of_le₀ (by linarith [hw₀ x]) (hp x).le) zero_le_one⟩
    have ha : Continuous a :=
      ((((hc i).sub hw).div ((hc i).add hw) (fun x => (hp x).ne')).max continuous_const).subtype_mk _
    have he (x y) (h : ∀ j, d j x = d j y) : a x = a y := by
      apply Subtype.ext
      simp only [a,w,h]
    have hL (b : C p) x : a (b • x) = a x := he _ _ fun j => by simp only [d,(F j).left]
    have hR b x : a (right b x) = a x := he _ _ fun j => by simp only [d,(F j).rightInv]
    have h₀ (x) (hx : (F i).val x = (0,1)) : ∀ᶠ y in 𝓝 x, a y = 0 := by
      have hz := (hd i x).mpr hx
      have hlt : d i x < w x := hz.symm ▸ hw₁ x hz
      filter_upwards [((hc i).continuousAt.eventually_lt hw.continuousAt hlt)] with y hy
      exact Subtype.ext (max_eq_right (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr hy.le) (hp y).le))
    obtain ⟨g,hg,hN,hE,hS⟩ := taper (F i) a ha hL hR h₀
    refine ⟨g,hg,hN,hE,?_⟩
    intro x j hj hjx
    have hwz : w x = 0 := Finset.prod_eq_zero (Finset.mem_erase.mpr
      ⟨hj,Finset.mem_univ _⟩) (max_eq_right (sub_nonpos.mpr hjx))
    apply hS x
    apply Subtype.ext
    have hpos := hp x
    rw [hwz,add_zero] at hpos
    simp [a,hwz,hpos.ne']
  choose G hg hN hE hS using term
  refine ⟨G,hg,hN,hE,?_⟩
  intro i j hij x
  rcases le_total (d j x) (d i x) with h|h
  · exact Or.inl (hS i x j hij.symm h)
  exact Or.inr (hS j x i hij h)

#print axioms separate

/-- For classes with disjoint north loci one may represent the sum with
exactly their union as north locus and the original germ on each piece. -/
theorem sum_germs (hd : k+1 < 4*n) (F : ι → Rep p N k n s)
    (hu : ∀ x i j, (F i).val x = (0,1) → (F j).val x = (0,1) → i = j) :
    letI := LensAddition44.addition p N k n s hd
    ∃ u : Rep p N k n s, cls u = ∑ i, cls (F i) ∧
      (∀ x, u.val x = (0,1) ↔ ∃ i, (F i).val x = (0,1)) ∧
      ∀ i x, (F i).val x = (0,1) → u.val =ᶠ[𝓝 x] (F i).val := by
  classical
  let _ := LensAddition44.addition p N k n s hd
  obtain ⟨G,hG,hN,hE,hA⟩ := separate F hu
  have W := LensAddition44.laws p N k n s hd
  obtain ⟨u,he,hc,_⟩ := LensFoldSum44.partial_fold
    (fun v : Rep p N k n s => cls v) (LensClassSum44.cls_base W)
    (fun _ _ h => LensClassSum44.cls_fold W h) G hA Finset.univ
  have eq (i : ι) x (h : (G i).val x ≠ (0,-1)) : u.val x = (G i).val x := by
    rw [he,Finset.sum_eq_single i, add_comm, sub_add_cancel]
    · intro j _ hj
      exact sub_eq_zero.mpr ((hA i j hj.symm x).resolve_left h)
    · simp
  have hns : ((0 : E n), (1 : ℝ)) ≠ (0,-1) := by norm_num
  refine ⟨u,hc.trans (Finset.sum_congr rfl fun i _ => (cls_eq_iff.mpr (hG i)).symm),?_,?_⟩
  · intro x
    constructor
    · intro h
      have hex : ∃ i, (G i).val x ≠ (0,-1) := by
        by_contra! hs
        apply hns
        rw [← h,he]
        simp only [hs,sub_self,Finset.sum_const_zero,add_zero]
      obtain ⟨i,hi⟩ := hex
      exact ⟨i,(hN i x).mp ((eq i x hi).symm.trans h)⟩
    · rintro ⟨i,hi⟩
      have hh := (hN i x).mpr hi
      exact (eq i x (hh ▸ hns)).trans hh
  · intro i x hx
    have hh := (hN i x).mpr hx
    have ho : ∀ᶠ y in 𝓝 x, (G i).val y ≠ (0,-1) :=
      (G i).cont.continuousAt.eventually_ne (by rw [hh]; exact hns)
    exact EventuallyEq.trans (ho.mono fun y hy => eq i y hy) (hE i x hx)

#print axioms sum_germs

end GrossCrossings.Directional.LensPrimary46
