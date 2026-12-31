import GrossCrossings.Directional.LensJoinAction41

/-!
# A contraction of every proper skeleton of a finite join

Shrink the original entries of a row to zero before introducing the
preferred label. The product of all preceding row masses allows at most
one previously empty row to become active. The identity of this first
empty row is used in the proof only, never in the continuous formula.
-/

noncomputable section
namespace GrossCrossings.Directional.LensJoinContract43

open LensSphere31 LensJoinAction41 LensJoinDim41 LensWeightJoin41
open scoped Classical

variable {p N : ℕ} [Fintype (C p)]

private def mass (x : J p N) (i : Fin N) : ℝ := ∑ g, x.val i g

private theorem mass_nn (x : J p N) (i : Fin N) : 0 ≤ mass x i :=
  Finset.sum_nonneg fun g _ => x.property.nonneg i g

private theorem le_mass (x : J p N) (i : Fin N) (g : C p) : x.val i g ≤ mass x i :=
  Finset.single_le_sum (f := x.val i) (fun g _ => x.property.nonneg i g) (Finset.mem_univ g)

private theorem empty_mass (x : J p N) {i : Fin N} (hi : i ∉ active x.val) :
    mass x i = 0 :=
  le_antisymm (le_of_not_gt fun h => hi (mem_active.mpr h)) (mass_nn x i)

private def tag (x : J p N) (t : unitInterval) (i : Fin N) : ℝ :=
  max 0 ((t : ℝ) - (1-t)*mass x i) *
    ∏ j ∈ Finset.Iio i, ((1-(t : ℝ))*mass x j)

private def raw (x : J p N) (t : unitInterval) (i : Fin N) (g : C p) : ℝ :=
  max 0 ((1-(t : ℝ))*x.val i g - t) + if g = 1 then tag x t i else 0

private theorem raw_nn (x : J p N) (t : unitInterval) (i : Fin N) (g : C p) :
    0 ≤ raw x t i g := by
  apply add_nonneg (le_max_left _ _)
  split
  · exact mul_nonneg (le_max_left _ _) (Finset.prod_nonneg fun j _ =>
      mul_nonneg (sub_nonneg.mpr t.property.2) (mass_nn x j))
  · exact le_rfl

private theorem raw_single (x : J p N) (t : unitInterval) (i : Fin N) (g h : C p)
    (hg : 0 < raw x t i g) (hh : 0 < raw x t i h) : g = h := by
  have ht := sub_nonneg.mpr t.property.2
  by_cases hc : (t : ℝ) ≤ (1-t)*mass x i
  · have hz : tag x t i = 0 := by
      rw [tag, max_eq_left (sub_nonpos.mpr hc), zero_mul]
    have hp (a : C p) (ha : 0 < raw x t i a) : 0 < x.val i a := by
      by_contra! he
      have hle := (mul_nonpos_of_nonneg_of_nonpos ht he).trans t.property.1
      simp [raw, hz, max_eq_left (sub_nonpos.mpr hle)] at ha
    exact x.property.single i g h (hp g hg) (hp h hh)
  · have hp (a : C p) (ha : 0 < raw x t i a) : a = 1 := by
      by_contra he
      have hle := (mul_le_mul_of_nonneg_left (le_mass x i a) ht).trans (le_of_not_ge hc)
      simp [raw, he, max_eq_left (sub_nonpos.mpr hle)] at ha
    exact (hp g hg).trans (hp h hh).symm

private theorem first_empty (x : J p N) (hx : dim x.val + 1 < N) :
    ∃ i : Fin N, i ∉ active x.val ∧ ∀ j < i, j ∈ active x.val := by
  let B := Finset.univ.filter fun i => i ∉ active x.val
  have hb : B.Nonempty := by
    by_contra hn
    have hall : (Finset.univ : Finset (Fin N)) ⊆ active x.val := by
      intro i hi
      by_contra h
      exact hn ⟨i, Finset.mem_filter.mpr ⟨hi,h⟩⟩
    have hh := Finset.card_le_card hall
    rw [Finset.card_univ, Fintype.card_fin, ← dim_add_one x.property] at hh
    exact hx.not_ge hh
  refine ⟨B.min' hb, (Finset.mem_filter.mp (B.min'_mem hb)).2, ?_⟩
  intro j hj
  by_contra hn
  exact hj.not_ge (Finset.min'_le B j (Finset.mem_filter.mpr ⟨Finset.mem_univ j,hn⟩))

private theorem raw_zero (x : J p N) : raw x 0 = x.val := by
  funext i g
  simp [raw,tag,max_eq_right (x.property.nonneg i g),
    max_eq_left (neg_nonpos.mpr (mass_nn x i))]

private theorem raw_pos (x : J p N) (hx : dim x.val + 1 < N) (t : unitInterval) :
    ∃ i g, 0 < raw x t i g := by
  rcases t.property.1.eq_or_lt with h | h
  · rw [show t = 0 by exact Subtype.ext h.symm, raw_zero]
    exact x.property.exists_pos
  rcases t.property.2.eq_or_lt with h₁ | h₁
  · let i : Fin N := ⟨0,by omega⟩
    have he : Finset.Iio i = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj =>
      (Nat.not_lt_zero j.val) (show j < i from Finset.mem_Iio.mp hj)
    refine ⟨i,1,?_⟩
    simp [raw,tag,he,h₁]
  obtain ⟨i,hi,hj⟩ := first_empty x hx
  have hp : 0 < tag x t i := by
    apply mul_pos
    · rw [empty_mass x hi, mul_zero, sub_zero]
      exact lt_max_of_lt_right h
    · exact Finset.prod_pos fun j hj' => mul_pos (sub_pos.mpr h₁)
        (mem_active.mp (hj j (Finset.mem_Iio.mp hj')))
  refine ⟨i,1,?_⟩
  rw [raw,if_pos rfl]
  exact add_pos_of_nonneg_of_pos (le_max_left _ _) hp

private theorem continuous_raw :
    Continuous (fun z : J p N × unitInterval => raw z.1 z.2) := by
  have hm (i : Fin N) : Continuous (fun z : J p N × unitInterval => mass z.1 i) :=
    continuous_finsetSum _ fun g _ => (continuous_apply g).comp
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst))
  have ht : Continuous (fun z : J p N × unitInterval => (z.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hu := continuous_const (y := (1 : ℝ)) |>.sub ht
  apply continuous_pi
  intro i
  apply continuous_pi
  intro g
  have hw : Continuous (fun z : J p N × unitInterval => z.1.val i g) :=
    (continuous_apply g).comp ((continuous_apply i).comp
      (continuous_subtype_val.comp continuous_fst))
  unfold raw
  apply (continuous_const.max ((hu.mul hw).sub ht)).add
  by_cases hg : g = 1
  · simp only [if_pos hg]
    exact (continuous_const.max (ht.sub (hu.mul (hm i)))).mul
      (continuous_finsetProd _ fun j _ => hu.mul (hm j))
  · simp only [if_neg hg]
    exact continuous_const

private theorem dim_bound (x : J p N) (hx : dim x.val + 1 < N) (t : unitInterval) :
    dim (normalize (raw x t)) ≤ dim x.val + 1 := by
  obtain ⟨j,hj,hmin⟩ := first_empty x hx
  have hv := valid_normalize (raw_nn x t) (raw_single x t) (raw_pos x hx t)
  have hh : dim (normalize (raw x t)) + 1 ≤ (insert j (active x.val)).card := by
    apply dim_add_one_le hv
    intro i hi g
    have ha : i ∉ active x.val := fun h => hi (Finset.mem_insert_of_mem h)
    have hj' : j < i := lt_of_le_of_ne
      (le_of_not_gt fun h => ha (hmin i h)) (fun h => hi (h ▸ Finset.mem_insert_self _ _))
    have hz : tag x t i = 0 := by
      unfold tag
      rw [Finset.prod_eq_zero (Finset.mem_Iio.mpr hj') (by rw [empty_mass x hj,mul_zero]),
        mul_zero]
    have hxi : x.val i g = 0 :=
      le_antisymm ((le_mass x i g).trans_eq (empty_mass x ha)) (x.property.nonneg i g)
    apply LensWeightJoin41.normalize_zero
    simp [raw,hz,hxi,max_eq_left (neg_nonpos.mpr t.property.1)]
  rw [Finset.card_insert_of_notMem hj, ← dim_add_one x.property] at hh
  omega

private theorem raw_one (x : J p N) (i : Fin N) (hi : i.val = 0) :
    raw x 1 = fun j g => if j = i then if g = 1 then 1 else 0 else 0 := by
  funext j g
  by_cases h : j = i
  · subst j
    have he : Finset.Iio i = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun l hl => by
      have hli : l < i := Finset.mem_Iio.mp hl
      omega
    simp [raw,tag,he]
  · have hij : i < j := by omega
    have hz : tag x 1 j = 0 := by
      unfold tag
      rw [Finset.prod_eq_zero (Finset.mem_Iio.mpr hij) (by simp), mul_zero]
    simp [raw,hz,h]

/-- A single contraction on the skeleton raises each face dimension by
at most one. No equivariance is imposed on this contraction. -/
theorem contract (p N k : ℕ) [Fintype (C p)] (hk : k+1 < N) :
    ∃ v : J p N, dim v.val = 0 ∧ ∃ H : {x : J p N // dim x.val ≤ k} × unitInterval → J p N,
      Continuous H ∧ (∀ x, H (x,0) = x.val) ∧ (∀ x, H (x,1) = v) ∧
      ∀ x t, dim (H (x,t)).val ≤ dim x.val.val + 1 := by
  let A := {x : J p N // dim x.val ≤ k}
  have hs (x : A) : dim x.val.val + 1 < N := Nat.lt_of_le_of_lt
    (Nat.succ_le_succ x.property) hk
  let H : A × unitInterval → J p N := fun z =>
    ⟨normalize (raw z.1.val z.2), valid_normalize (raw_nn _ _)
      (raw_single _ _) (raw_pos z.1.val (hs z.1) z.2)⟩
  let i : Fin N := ⟨0,by omega⟩
  let w : Fin N → C p → ℝ := fun j g => if j = i then if g = 1 then 1 else 0 else 0
  have hw : Valid w := by
    constructor
    · intro j g
      simp only [w]
      split_ifs <;> simp
    · simp [w]
    · intro j g h hg hh
      by_cases he : j = i
      · by_cases hg' : g = 1
        · by_cases hh' : h = 1
          · exact hg'.trans hh'.symm
          · simp [w,he,hh'] at hh
        · simp [w,he,hg'] at hg
      · simp [w,he] at hg
  let e : J p N := ⟨w,hw⟩
  have he : dim e.val = 0 := by
    have hc := dim_add_one_le e.property {i} (by
      intro j hj g
      simp [e,w,Finset.notMem_singleton.mp hj])
    rw [Finset.card_singleton] at hc
    omega
  refine ⟨e,he,H,?_,?_,?_,?_⟩
  · have hr : Continuous (fun z : A × unitInterval => raw z.1.val z.2) :=
      continuous_raw.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    exact (continuous_normalize hr (fun _ => raw_nn _ _)
      (fun z => raw_pos z.1.val (hs z.1) z.2)).subtype_mk _
  · intro x
    apply Subtype.ext
    exact (congrArg LensWeightJoin41.normalize (raw_zero x.val)).trans x.val.property.normalize_eq
  · intro x
    apply Subtype.ext
    exact (congrArg LensWeightJoin41.normalize (raw_one x.val i rfl)).trans hw.normalize_eq
  · exact fun x t => dim_bound x.val (hs x) t

#print axioms contract
end GrossCrossings.Directional.LensJoinContract43
