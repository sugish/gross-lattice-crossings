import GrossCrossings.Directional.DiagonalSlice

/-!
# Short points of a plane lattice

Pairwise determinant divisibility and two independent points suffice
for the short-vector count. No lattice basis or successive minimum
hypothesis is required. We minimize the sup norm over the nonzero
points and their nonzero differences.
-/

namespace GrossCrossings.Directional.EnergyPlane
open Finset

abbrev Point := ℤ × ℤ

def det (x y : Point) : ℤ := x.1*y.2-x.2*y.1

def height (x : Point) : ℤ := max |x.1| |x.2|

private theorem height_pos {x : Point} (hx : x ≠ 0) : 0 < height x := by
  by_contra! h
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
  apply hx
  exact Prod.ext (abs_nonpos_iff.mp h₁) (abs_nonpos_iff.mp h₂)

private theorem prod_abs (x y : ℤ) : |x*y| = |x| * |y| := by
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · rw [abs_of_nonneg (mul_nonneg hx hy),abs_of_nonneg hx,abs_of_nonneg hy]
  · rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hx hy),abs_of_nonneg hx,abs_of_nonpos hy,
      mul_neg]
  · rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hx hy),abs_of_nonpos hx,abs_of_nonneg hy,
      neg_mul]
  · rw [abs_of_nonneg (mul_nonneg_of_nonpos_of_nonpos hx hy),abs_of_nonpos hx,abs_of_nonpos hy,
      neg_mul_neg]

private theorem det_bound {V : ℤ} {x : Point} (p : Point) (hx : height x ≤ V) :
    |det p x| ≤ 2 * height p * V := by
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hx
  apply (abs_sub _ _).trans
  rw [prod_abs,prod_abs,show 2 * height p * V = height p * V + height p * V by ring]
  have ha : 0 ≤ height p := (abs_nonneg p.1).trans (le_max_left ..)
  exact add_le_add (mul_le_mul (le_max_left ..) h₂ (abs_nonneg _) ha)
    (mul_le_mul (le_max_right ..) h₁ (abs_nonneg _) ha)

private theorem some_row {p x y : Point} (hp : p ≠ 0) (hxy : det x y ≠ 0) :
    det p x ≠ 0 ∨ det p y ≠ 0 := by
  by_contra! h
  apply hp
  have he (v : ℤ) (hv : v * det x y = 0) : v = 0 := (mul_eq_zero.mp hv).resolve_right hxy
  apply Prod.ext
  · apply he
    rw [show p.1 * det x y = x.1 * det p y - y.1 * det p x by unfold det; ring]
    rw [h.1,h.2]
    ring
  · apply he
    rw [show p.2 * det x y = x.2 * det p y - y.2 * det p x by unfold det; ring]
    rw [h.1,h.2]
    ring

private def coord (p x : Point) := if |p.2| ≤ |p.1| then x.1 else x.2

private theorem coordinate_of_equal_rows {p x y : Point}
    (hp : 0 < height p) (he : det p x = det p y) :
    height (x-y) = |coord p x - coord p y| := by
  have hm : |p.1| * |x.2-y.2| = |p.2| * |x.1-y.1| := by
    rw [← prod_abs,← prod_abs]
    congr 1
    unfold det at he
    linarith
  unfold coord height at *
  simp only [Prod.fst_sub,Prod.snd_sub]
  by_cases h : |p.2| ≤ |p.1|
  · rw [if_pos h,if_pos h,max_eq_left h] at *
    apply max_eq_left
    apply le_of_mul_le_mul_left _ hp
    rw [hm]
    exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  · have h' := le_of_not_ge h
    rw [if_neg h,if_neg h,max_eq_right h'] at *
    apply max_eq_right
    apply le_of_mul_le_mul_left _ hp
    rw [← hm]
    exact mul_le_mul_of_nonneg_right h' (abs_nonneg _)

private theorem same_slot {a x y : ℤ} (ha : 0 < a) (he : x/a = y/a) :
    |x-y| < a := by
  have hx := Int.emod_add_mul_ediv x a
  rw [he] at hx
  have hy := Int.emod_add_mul_ediv y a
  have hx₁ := Int.emod_nonneg x ha.ne'
  have hy₁ := Int.emod_nonneg y ha.ne'
  have hx₂ := Int.emod_lt_of_pos x ha
  have hy₂ := Int.emod_lt_of_pos y ha
  rw [abs_lt]
  omega

private theorem box_slots {k V : ℤ} (W : Finset Point) (p : Point)
    (hk : 0 < k) (hp : 0 < height p)
    (hv : ∀ x ∈ W, height x ≤ V)
    (hd : ∀ x ∈ W, k ∣ det p x)
    (hs : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → height p ≤ height (x-y)) :
    W.card ≤ ((4*height p*V)/k+1).toNat * ((2*V)/height p+1).toNat := by
  let a := height p
  let row (x : Point) := (det p x+2*a*V)/k
  let col (x : Point) := (coord p x + V)/a
  let tag (x : Point) := (row x,col x)
  have hinj : Set.InjOn tag (W : Set Point) := by
    intro x hx y hy he
    have hr : row x = row y := congrArg Prod.fst he
    have hc : col x = col y := congrArg Prod.snd he
    have hmod : (det p x+2*a*V)%k = (det p y+2*a*V)%k := by
      apply Int.modEq_iff_dvd.mpr
      rw [add_sub_add_right_eq_sub]
      exact dvd_sub (hd _ hy) (hd _ hx)
    have he' : det p x = det p y := by
      have hm := Int.emod_add_mul_ediv (det p x+2*a*V) k
      unfold row at hr
      rw [hmod,hr] at hm
      exact add_right_cancel (hm.symm.trans (Int.emod_add_mul_ediv _ _))
    by_contra hh
    have h := hs _ hx _ hy hh
    rw [coordinate_of_equal_rows hp he'] at h
    have hlt := same_slot hp hc
    rw [add_sub_add_right_eq_sub] at hlt
    exact hlt.not_ge h
  have hsub : W.image tag ⊆ Icc (0:ℤ) ((4*a*V)/k) ×ˢ Icc (0:ℤ) ((2*V)/a) := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    have hrow : -2*a*V ≤ det p x ∧ det p x ≤ 2*a*V := by
      rw [neg_mul,neg_mul]
      exact abs_le.mp (det_bound p (hv x hx))
    have hcol : -V ≤ coord p x ∧ coord p x ≤ V := by
      obtain ⟨h₁,h₂⟩ := max_le_iff.mp (hv x hx)
      unfold coord
      split
      · exact abs_le.mp h₁
      · exact abs_le.mp h₂
    change (row x,col x) ∈ _
    simp only [mem_product,mem_Icc,row,col]
    refine ⟨⟨Int.ediv_nonneg (by linarith only [hrow.1]) hk.le,Int.ediv_le_ediv hk ?_⟩,
      ⟨Int.ediv_nonneg (by linarith only [hcol.1]) hp.le,
      Int.ediv_le_ediv hp (by linarith only [hcol.2])⟩⟩
    linarith only [hrow.2]
  have h := card_le_card hsub
  rw [card_image_of_injOn hinj,card_product,Int.card_Icc,Int.card_Icc] at h
  simpa [a] using h


private theorem slot_scale {k a V : ℤ} (hk : 0 < k) (ha : 0 < a)
    (hav : a ≤ V) (hka : k ≤ 2*a*V) :
    (((4*a*V)/k+1).toNat : ℤ) * (((2*V)/a+1).toNat : ℤ) * k ≤ 18 * V^2 := by
  have hv : 0 < V := ha.trans_le hav
  have h₁ : 0 ≤ 4*a*V/k := Int.ediv_nonneg (by positivity) hk.le
  have h₂ : 0 ≤ 2*V/a := Int.ediv_nonneg (by positivity) ha.le
  rw [Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega)]
  have hf : (4*a*V/k+1)*k ≤ 6*a*V := by
    have h := Int.emod_add_mul_ediv (4*a*V) k
    linarith only [h,Int.emod_nonneg (4*a*V) hk.ne',hka]
  have hg : (2*V/a+1)*a ≤ 3*V := by
    have h := Int.emod_add_mul_ediv (2*V) a
    linarith only [h,Int.emod_nonneg (2*V) ha.ne',hav]
  apply le_of_mul_le_mul_right _ ha
  calc
    _ = ((4*a*V/k+1)*k)*((2*V/a+1)*a) := by ring
    _ ≤ (6*a*V)*(3*V) := mul_le_mul hf hg (by positivity) (by positivity)
    _ = _ := by ring

/-- Given two independent points and pairwise determinant divisibility,
a finite subset of the square has at most 18 V²/k elements. -/
theorem rank_two {W : Finset Point} {k V : ℤ} (hk : 0 < k)
    (hv : ∀ x ∈ W, height x ≤ V)
    (hd : ∀ x ∈ W, ∀ y ∈ W, k ∣ det x y)
    (hr : ∃ x ∈ W, ∃ y ∈ W, det x y ≠ 0) :
    (W.card:ℤ) * k ≤ 18 * V^2 := by
  obtain ⟨x,hx,y,hy,hxy⟩ := hr
  let S := (W ∪ (W ×ˢ W).image (fun t => t.1-t.2)).erase 0
  have hx' : x ∈ S := by
    refine mem_erase.mpr ⟨?_,mem_union_left _ hx⟩
    rintro rfl
    exact hxy (by simp [det])
  obtain ⟨p,hp,hmin⟩ := exists_min_image S height ⟨x,hx'⟩
  have hp₀ := (mem_erase.mp hp).1
  have hp' := height_pos hp₀
  have hpv := (hmin x hx').trans (hv x hx)
  have hd' (v : Point) (h : v ∈ W) : k ∣ det p v := by
    rcases mem_union.mp (mem_erase.mp hp).2 with h₁|h₂
    · exact hd _ h₁ _ h
    obtain ⟨⟨v₁,v₂⟩,hpair,rfl⟩ := mem_image.mp h₂
    obtain ⟨hv₁,hv₂⟩ := mem_product.mp hpair
    simp only at hv₁ hv₂ ⊢
    rw [show det (v₁-v₂) v = det v₁ v - det v₂ v by simp [det]; ring]
    exact dvd_sub (hd _ hv₁ _ h) (hd _ hv₂ _ h)
  have hs (v : Point) (hv' : v ∈ W) (w : Point) (hw : w ∈ W) (hne : v ≠ w) :
      height p ≤ height (v-w) := by
    apply hmin
    exact mem_erase.mpr ⟨sub_ne_zero.mpr hne,mem_union_right _
      (mem_image.mpr ⟨(v,w),mem_product.mpr ⟨hv',hw⟩,rfl⟩)⟩
  have hka (v : Point) (h : v ∈ W) (hne : det p v ≠ 0) : k ≤ 2 * height p * V := by
    apply le_trans _ (det_bound p (hv _ h))
    apply Int.le_of_dvd (abs_pos.mpr hne)
    rcases le_total 0 (det p v) with h'|h'
    · rw [abs_of_nonneg h']
      exact hd' _ h
    · rw [abs_of_nonpos h']
      exact dvd_neg.mpr (hd' _ h)
  have hb := Int.ofNat_le.mpr (box_slots W p hk hp' hv hd' hs)
  rw [Int.natCast_mul] at hb
  apply (mul_le_mul_of_nonneg_right hb hk.le).trans
  apply slot_scale hk hp' hpv
  rcases some_row hp₀ hxy with cx | cy
  · exact hka x hx cx
  · exact hka y hy cy

/-- A single linear congruence with a unit value gives the determinant
condition used in the dual problem, also for a composite index. -/
theorem linear_congruence {W : Finset Point} {k V f g : ℤ} {e : Point}
    (hk : 0 < k) (hv : ∀ x ∈ W, height x ≤ V)
    (hu : IsCoprime k (Diagonal.linear f g e))
    (hs : ∀ x ∈ W, k ∣ Diagonal.linear f g x)
    (hr : ∃ x ∈ W, ∃ y ∈ W, det x y ≠ 0) :
    (W.card:ℤ) * k ≤ 18 * V^2 := by
  refine rank_two hk hv ?_ hr
  intro x hx y hy
  apply hu.dvd_of_dvd_mul_left
  rw [show Diagonal.linear f g e * det x y =
      Diagonal.linear f g x * det e y + Diagonal.linear f g y * det x e by
        simp [Diagonal.linear,det]; ring]
  exact dvd_add (dvd_mul_of_dvd_left (hs x hx) _) (dvd_mul_of_dvd_left (hs y hy) _)

end GrossCrossings.Directional.EnergyPlane
