import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The larger centered lift for odd coprime moduli

The rows with c = 3 or 7 in atom-offsets.md use one nonzero sign pair at
each of c and q. We only use oddness and coprimality, not primality.
-/

namespace GrossCrossings.Directional.AtomMax

variable {c q m t u v h r : ℤ}

/-- A positive representative of a nonzero sign pair. -/
def Half (m t : ℤ) : Prop := 0 < t ∧ 2*t < m

/-- One progression in the description of the larger root. -/
def Progression (c q k t : ℤ) : Prop :=
  0 < k ∧ k < c ∧ k*q < 2*t ∧ 2*t < c*q ∧ 2*t ≡ k*q [ZMOD c]

def Candidate (c q t : ℤ) : Prop := ∃ k, Progression c q k t

/-- Orient u to agree modulo q, with opposite sign modulo c. -/
def Opposite (c q t u : ℤ) : Prop := u ≡ -t [ZMOD c] ∧ u ≡ t [ZMOD q]

def Signed (m t h : ℤ) : Prop := t ≡ h [ZMOD m] ∨ t ≡ -h [ZMOD m]

def Roots (c q h r t : ℤ) : Prop := Signed c t h ∧ Signed q t r

theorem candidate_iff (hq : 0 < q) :
    Candidate c q t ↔ 2*t < c*q ∧ ∃ u, Opposite c q t u ∧ -t < u ∧ u < t := by
  constructor
  · rintro ⟨k,hk,_,hlt,ht,he⟩
    have hkq := mul_pos hk hq
    refine ⟨ht,t-k*q,⟨?_,?_⟩,by omega,by omega⟩
    · rw [Int.modEq_iff_dvd] at he ⊢
      rwa [show -t-(t-k*q) = k*q-2*t by ring]
    · exact Int.modEq_iff_dvd.mpr ⟨k, by ring⟩
  · rintro ⟨ht,u,⟨hc,hu⟩,hlo,hhi⟩
    obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp hu
    rw [mul_comm q k] at hk
    refine ⟨k,?_,?_,by omega,ht,?_⟩
    · exact pos_of_mul_pos_left (show 0 < k*q by omega) hq.le
    · exact lt_of_mul_lt_mul_right (show k*q < c*q by omega) hq.le
    · rw [Int.modEq_iff_dvd] at hc ⊢
      rwa [show k*q-2*t = -t-u by omega]

private def Centered (m x : ℤ) : Prop := -m < 2*x ∧ 2*x < m

private theorem centered_eq (hx : Centered m t) (hy : Centered m u)
    (he : t ≡ u [ZMOD m]) : t = u := by
  unfold Centered at *
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (Int.modEq_iff_dvd.mp he) (by omega)
  omega

private theorem crt_eq (hco : IsCoprime c q)
    (hx : Centered (c*q) t) (hy : Centered (c*q) u)
    (hc : t ≡ u [ZMOD c]) (hq : t ≡ u [ZMOD q]) : t = u := by
  apply centered_eq hx hy
  rw [Int.modEq_iff_dvd] at hc hq ⊢
  exact hco.mul_dvd hc hq

/-- Distinct progressions are disjoint. -/
theorem progression_unique {k l : ℤ} (hco : IsCoprime c q)
    (hk : Progression c q k t) (hl : Progression c q l t) : k = l := by
  have hd := Int.modEq_iff_dvd.mp (hk.2.2.2.2.symm.trans hl.2.2.2.2)
  rw [← sub_mul] at hd
  unfold Progression at hk hl
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hco.dvd_of_dvd_mul_right hd) (by omega)
  omega

private theorem Centered.neg (ht : Centered m t) : Centered m (-t) := by
  unfold Centered at *
  omega

private theorem Half.centered (ht : Half m t) : Centered m t := by
  unfold Half at ht
  unfold Centered
  omega

private theorem Half.not_neg (ht : Half m t) : ¬ t ≡ -t [ZMOD m] := by
  intro he
  have := centered_eq ht.centered ht.centered.neg he
  exact (ne_of_gt ht.1) (by omega)

private theorem Signed.symm (ht : Signed m t h) : Signed m h t := by
  rcases ht with he|he
  · exact Or.inl he.symm
  · exact Or.inr (by simpa using he.neg.symm)

private theorem Signed.neg (ht : Signed m t h) : Signed m (-t) h := by
  rcases ht with he|he
  · exact Or.inr he.neg
  · exact Or.inl (by simpa using he.neg)

private theorem Signed.trans (ht : Signed m t h) (hu : Signed m h u) : Signed m t u := by
  rcases ht with he|he
  · exact hu.imp he.trans he.trans
  · exact hu.neg.imp he.trans he.trans

private theorem Roots.neg (ht : Roots c q h r t) : Roots c q h r (-t) :=
  ⟨ht.1.neg,ht.2.neg⟩

private theorem Opposite.neg (hu : Opposite c q t u) : Opposite c q (-t) (-u) :=
  ⟨hu.1.neg,hu.2.neg⟩

private theorem Opposite.symm (hu : Opposite c q t u) : Opposite c q u t :=
  ⟨by simpa using hu.1.neg.symm,hu.2.symm⟩

theorem Candidate.half (ht : Candidate c q t) (hq : 0 < q) : Half (c*q) t := by
  obtain ⟨hlt,u,_,hlo,hhi⟩ := (candidate_iff hq).mp ht
  exact ⟨by omega,hlt⟩

/-- Every centered representative of this pair has absolute value at most t. -/
theorem Candidate.maximal (ht : Candidate c q t) (hco : IsCoprime c q)
    (hq : 0 < q) (hrt : Roots c q h r t) (hrv : Roots c q h r v)
    (hv : -(c*q) < 2*v ∧ 2*v < c*q) : -t ≤ v ∧ v ≤ t := by
  obtain ⟨hlt,u,hu,hlo,hhi⟩ := (candidate_iff hq).mp ht
  have htu := (ht.half hq).centered
  have huu : Centered (c*q) u := by unfold Centered; omega
  have aux (z : ℤ) (hz : Centered (c*q) z) (hzc : Signed c z t)
      (hzq : z ≡ t [ZMOD q]) : -t ≤ z ∧ z ≤ t := by
    rcases hzc with he|he
    · have := crt_eq hco hz htu he hzq
      omega
    · have := crt_eq hco hz huu (he.trans hu.1.symm) (hzq.trans hu.2.symm)
      omega
  have hvc := hrv.1.trans hrt.1.symm
  rcases hrv.2.trans hrt.2.symm with he|he
  · exact aux v hv hvc he
  · have := aux (-v) (Centered.neg hv) hvc.neg (by simpa using he.neg)
    omega

theorem candidate_unique (hco : IsCoprime c q) (hq : 0 < q)
    (ht : Candidate c q t) (hu : Candidate c q u)
    (hrt : Roots c q h r t) (hru : Roots c q h r u) : t = u :=
  le_antisymm (hu.maximal hco hq hru hrt (ht.half hq).centered).2
    (ht.maximal hco hq hrt hru (hu.half hq).centered).2

private def center (m x : ℤ) : ℤ :=
  if 2*(x%m) < m then x%m else x%m - m

private theorem center_spec (hm : 0 < m) (ho : Odd m) (x : ℤ) :
    Centered m (center m x) ∧ center m x ≡ x [ZMOD m] := by
  have h₁ := Int.emod_nonneg x hm.ne'
  have h₂ := Int.emod_lt_of_pos x hm
  have he : x%m ≡ x [ZMOD m] := Int.emod_emod _ _
  obtain ⟨a,ha⟩ := ho
  unfold center Centered
  split
  · exact ⟨by omega,he⟩
  · exact ⟨by omega,Int.ModEq.trans (Int.modEq_iff_dvd.mpr ⟨1,by ring⟩) he⟩

private theorem lift (hcq : 0 < c*q) (ho : Odd (c*q)) (hco : IsCoprime c q)
    (h r : ℤ) : ∃ t, Centered (c*q) t ∧ t ≡ h [ZMOD c] ∧ t ≡ r [ZMOD q] := by
  obtain ⟨a,b,hab⟩ := hco
  let n := b*q*h + a*c*r
  obtain ⟨ht,he⟩ := center_spec hcq ho n
  have hd := Int.modEq_iff_dvd.mp he
  refine ⟨_,ht,?_,?_⟩
  · apply Int.ModEq.trans (Int.modEq_iff_dvd.mpr ((dvd_mul_right c q).trans hd))
    refine Int.modEq_iff_dvd.mpr ⟨a*(h-r),?_⟩
    unfold n
    linarith only [congrArg (fun l => l*h) hab]
  · apply Int.ModEq.trans (Int.modEq_iff_dvd.mpr ((dvd_mul_left q c).trans hd))
    refine Int.modEq_iff_dvd.mpr ⟨b*(r-h),?_⟩
    unfold n
    linarith only [congrArg (fun l => l*r) hab]

/-- Every pair gives one and only one larger absolute lift. -/
theorem existsUnique_candidate (hc : 0 < c) (hq : 0 < q) (oc : Odd c) (oq : Odd q)
    (hco : IsCoprime c q) (hh : Half c h) (hr : Half q r) :
    ∃! t, Candidate c q t ∧ Roots c q h r t := by
  obtain ⟨x,hx,hxc,hxq⟩ := lift (mul_pos hc hq) (oc.mul oq) hco h r
  obtain ⟨y,hy,hyc,hyq⟩ := lift (mul_pos hc hq) (oc.mul oq) hco (-h) r
  have hxy : Opposite c q x y := ⟨hyc.trans hxc.neg.symm,hyq.trans hxq.symm⟩
  have rx : Roots c q h r x := ⟨Or.inl hxc,Or.inl hxq⟩
  have ry : Roots c q h r y := ⟨Or.inr hyc,Or.inl hyq⟩
  have h₁ : x ≠ y := by
    intro he
    rw [he] at hxc
    exact hh.not_neg (hxc.symm.trans hyc)
  have h₂ : x ≠ -y := by
    intro he
    rw [he] at hxq
    exact hr.not_neg (hxq.symm.trans hyq.neg)
  have win {a b : ℤ} (ha : Centered (c*q) a) (ra : Roots c q h r a)
      (he : Opposite c q a b) (hb : -a < b ∧ b < a) :
      ∃! t, Candidate c q t ∧ Roots c q h r t := by
    have top := (candidate_iff hq).mpr ⟨ha.2,b,he,hb⟩
    exact ⟨a,⟨top,ra⟩,fun _ hu => candidate_unique hco hq hu.1 top hu.2 ra⟩
  rcases (show (-x < y ∧ y < x) ∨ (x < -y ∧ -y < -x) ∨
      (-y < x ∧ x < y) ∨ (y < -x ∧ -x < -y) by omega) with h|h|h|h
  · exact win hx rx hxy h
  · exact win hx.neg rx.neg hxy.neg (by omega)
  · exact win hy ry hxy.symm h
  · exact win hy.neg ry.neg hxy.symm.neg (by omega)

/-- Conversely, any maximum of the positive absolute lifts lies in
the arithmetic progressions. -/
theorem candidate_iff_maximal (hc : 0 < c) (hq : 0 < q) (oc : Odd c) (oq : Odd q)
    (hco : IsCoprime c q) (hh : Half c h) (hr : Half q r)
    (ht : Half (c*q) t) (hrt : Roots c q h r t) :
    Candidate c q t ↔ ∀ v, Half (c*q) v → Roots c q h r v → v ≤ t := by
  constructor
  · exact fun top _ hv hrv => (top.maximal hco hq hrt hrv hv.centered).2
  · intro hmax
    obtain ⟨u,⟨hu,hru⟩,_⟩ := existsUnique_candidate hc hq oc oq hco hh hr
    have he := le_antisymm (hmax u (hu.half hq) hru)
      (hu.maximal hco hq hru hrt ht.centered).2
    exact he ▸ hu

/-- A vanishing local residue would identify the smaller lift with
the larger one, up to a global sign. -/
theorem Candidate.nonzero (ht : Candidate c q t) (hco : IsCoprime c q) (hq : 0 < q) :
    ¬ t ≡ 0 [ZMOD c] ∧ ¬ t ≡ 0 [ZMOD q] := by
  obtain ⟨hlt,u,hu,hlo,hhi⟩ := (candidate_iff hq).mp ht
  have hx := (ht.half hq).centered
  have hy : Centered (c*q) u := by unfold Centered; omega
  constructor
  · intro he
    have hneg : -t ≡ 0 [ZMOD c] := by simpa using he.neg
    exact hhi.ne (crt_eq hco hy hx (hu.1.trans (hneg.trans he.symm)) hu.2)
  · intro he
    have hneg : -t ≡ 0 [ZMOD q] := by simpa using he.neg
    exact hlo.ne (crt_eq hco hy hx.neg hu.1 (hu.2.trans (he.trans hneg.symm))).symm

private theorem signed_exists (hm : 0 < m) (om : Odd m) (hne : ¬ t ≡ 0 [ZMOD m]) :
    ∃ h, Half m h ∧ Signed m t h := by
  obtain ⟨⟨hlo,hhi⟩,he⟩ := center_spec hm om t
  have hz : center m t ≠ 0 := by
    intro h
    rw [h] at he
    exact hne he.symm
  rcases lt_or_gt_of_ne hz with hh|hh
  · exact ⟨-(center m t),⟨by omega,by omega⟩,Or.inr (by simpa using he.symm)⟩
  · exact ⟨center m t,⟨hh,hhi⟩,Or.inl he.symm⟩

private theorem signed_unique (hh : Half m h) (hr : Half m r)
    (he : Signed m t h) (hf : Signed m t r) : h = r := by
  rcases he.symm.trans hf with hs|hs
  · exact centered_eq hh.centered hr.centered hs
  · have := centered_eq hh.centered hr.centered.neg hs
    have := hh.1
    have := hr.1
    omega

private def halves (m : ℤ) : Finset ℤ := Finset.Icc 1 ((m-1)/2)

private theorem mem_halves : t ∈ halves m ↔ Half m t := by
  rw [halves,Finset.mem_Icc,Half]
  omega

/-- The support of the largest centered lift, counted without multiplicity. -/
noncomputable def support (c q : ℤ) : Finset ℤ := by
  classical
  exact (halves (c*q)).filter (Candidate c q)

theorem mem_support (hq : 0 < q) : t ∈ support c q ↔ Candidate c q t := by
  classical
  rw [support,Finset.mem_filter,mem_halves]
  exact ⟨And.right,fun ht => ⟨ht.half hq,ht⟩⟩

private theorem card_pairs (hc : 0 < c) (hq : 0 < q) (oc : Odd c) (oq : Odd q)
    (hco : IsCoprime c q) :
    (support c q).card = (halves c ×ˢ halves q).card := by
  have pairs (t : ℤ) (ht : t ∈ support c q) :
      ∃ p ∈ halves c ×ˢ halves q, Roots c q p.1 p.2 t := by
    obtain ⟨hnc,hnq⟩ := ((mem_support hq).mp ht).nonzero hco hq
    obtain ⟨h,hh,he⟩ := signed_exists hc oc hnc
    obtain ⟨r,hr,hf⟩ := signed_exists hq oq hnq
    exact ⟨(h,r),Finset.mem_product.mpr ⟨mem_halves.mpr hh,mem_halves.mpr hr⟩,he,hf⟩
  let f := fun t ht => Classical.choose (pairs t ht)
  have hf (t : ℤ) (ht : t ∈ support c q) :
      f t ht ∈ halves c ×ˢ halves q ∧ Roots c q (f t ht).1 (f t ht).2 t :=
    Classical.choose_spec (pairs t ht)
  apply Finset.card_bij f (fun t ht => (hf t ht).1)
  · intro t ht u hu he
    have hrt := (hf t ht).2
    rw [he] at hrt
    exact candidate_unique hco hq ((mem_support hq).mp ht) ((mem_support hq).mp hu)
      hrt (hf u hu).2
  · rintro ⟨h,r⟩ hp
    obtain ⟨hh,hr⟩ := Finset.mem_product.mp hp
    obtain ⟨t,⟨ht,he⟩,_⟩ := existsUnique_candidate hc hq oc oq hco
      (mem_halves.mp hh) (mem_halves.mp hr)
    have hs := (mem_support hq).mpr ht
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp (hf t hs).1
    exact ⟨t,hs,Prod.ext
      (signed_unique (mem_halves.mp h₁) (mem_halves.mp hh) (hf t hs).2.1 he.1)
      (signed_unique (mem_halves.mp h₂) (mem_halves.mp hr) (hf t hs).2.2 he.2)⟩

theorem card_support (hc : 0 < c) (hq : 0 < q) (oc : Odd c) (oq : Odd q)
    (hco : IsCoprime c q) : (support c q).card = ((c-1)*(q-1)/4).toNat := by
  rw [card_pairs hc hq oc oq hco, Finset.card_product, halves, halves,
    Int.card_Icc, Int.card_Icc, add_sub_cancel_right, add_sub_cancel_right]
  have hdiv : (c-1)*(q-1)/4 = ((c-1)/2)*((q-1)/2) := by
    obtain ⟨a,ha⟩ := oc
    obtain ⟨b,hb⟩ := oq
    rw [show (c-1)/2 = a by omega, show (q-1)/2 = b by omega, ha, hb]
    rw [show (2*a+1-1)*(2*b+1-1) = 4*(a*b) by ring]
    omega
  rw [hdiv]
  apply Int.ofNat_inj.mp
  rw [Int.natCast_mul, Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega),
      Int.toNat_of_nonneg (mul_nonneg (by omega) (by omega))]

end GrossCrossings.Directional.AtomMax
