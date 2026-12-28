import GrossCrossings.Directional.DiagonalSlice

/-!
# Primitive directions of rare hits

The arithmetic statements (8) and (9) of the rare-hit calculation.
The determinant inequalities are finite, so one may use integer endpoints
obtained by taking floors of a real half-open window.
-/

namespace GrossCrossings.Directional.RareDirection

def grid (D j q c : ℤ) : Prop := D ∣ q*j-c

def height (q c : ℤ) : ℤ := max |q| |c|

def shortest (D j q c : ℤ) : Prop :=
  grid D j q c ∧ (q ≠ 0 ∨ c ≠ 0) ∧
    ∀ r g, grid D j r g → (r ≠ 0 ∨ g ≠ 0) → height q c ≤ height r g

variable {D E j n q c r g : ℤ}

private theorem cop_res {x y d : ℤ} (hx : IsCoprime x d) (hd : d ∣ x-y) :
    IsCoprime y d := by
  obtain ⟨s,t,h⟩ := hx
  obtain ⟨l,hl⟩ := hd
  refine ⟨s,t+s*l,?_⟩
  linarith only [h,congrArg (s * ·) hl]

theorem hit_grid (D E j n : ℤ) : grid D j (E-D) (E*j-D*n) := by
  exact ⟨n-j,by ring⟩

private theorem mul_abs (x y : ℤ) : |x*y| = |x| * |y| := by
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · rw [abs_of_nonneg (mul_nonneg hx hy),abs_of_nonneg hx,abs_of_nonneg hy]
  · rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hx hy),abs_of_nonneg hx,abs_of_nonpos hy,
      mul_neg]
  · rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hx hy),abs_of_nonpos hx,abs_of_nonneg hy,
      neg_mul]
  · rw [abs_of_nonneg (mul_nonneg_of_nonpos_of_nonpos hx hy),abs_of_nonpos hx,abs_of_nonpos hy,
      neg_mul_neg]

theorem collinear (h₁ : grid D j q c) (h₂ : grid D j r g)
    (hl : |q| * |g| + |c| * |r| < D) : q*g = c*r := by
  have hd : D ∣ q*g-c*r := by
    rw [show q*g-c*r = r*(q*j-c)-q*(r*j-g) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right h₁ _) (dvd_mul_of_dvd_right h₂ _)
  have hlt := abs_sub (q*g) (c*r)
  rw [mul_abs,mul_abs] at hlt
  apply sub_eq_zero.mp
  have hlt' := (hlt.trans_lt hl).trans_le (le_abs_self D)
  rw [← Int.natCast_natAbs,← Int.natCast_natAbs] at hlt'
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by exact_mod_cast hlt')

private theorem line_multiple (hp : IsCoprime q c) (hq : q ≠ 0)
    (he : q*g = c*r) : ∃ t : ℤ, r = q*t ∧ g = c*t := by
  obtain ⟨t,ht⟩ := hp.dvd_of_dvd_mul_left (show q ∣ c*r from ⟨g,he.symm⟩)
  refine ⟨t,ht,mul_left_cancel₀ hq ?_⟩
  rw [he,ht]
  ring

/-- Dividing out a common factor still gives a grid point because the
first coordinate of the collinear hit is a unit modulo D. -/
theorem primitive (hs : shortest D j q c) (hq : 0 < q)
    (h₂ : grid D j r g) (hr : IsCoprime r D) (he : q*g = c*r) :
    IsCoprime q c := by
  let d : ℤ := Int.gcd q c
  have hd : 0 < d := by unfold d; exact_mod_cast Int.gcd_pos_of_ne_zero_left c hq.ne'
  obtain ⟨x,hx⟩ := (show d ∣ q from Int.gcd_dvd_left q c)
  obtain ⟨y,hy⟩ := (show d ∣ c from Int.gcd_dvd_right q c)
  have hx0 : x ≠ 0 := by
    intro hx0
    rw [hx0,mul_zero] at hx
    exact hq.ne' hx
  have hline : x*g = y*r := by
    rw [hx,hy,mul_assoc,mul_assoc] at he
    exact mul_left_cancel₀ hd.ne' he
  have hxy : grid D j x y := by
    apply hr.symm.dvd_of_dvd_mul_left
    rw [show r*(x*j-y) = x*(r*j-g) by linarith only [hline]]
    exact dvd_mul_of_dvd_right h₂ _
  have hmin := hs.2.2 x y hxy (.inl hx0)
  have hpos : 0 < height x y := lt_of_lt_of_le (abs_pos.mpr hx0) (le_max_left ..)
  have heq : height q c = d * height x y := by
    unfold height
    rw [hx,hy,mul_abs,mul_abs,abs_of_pos hd,mul_max_of_nonneg _ _ hd.le]
  rw [heq] at hmin
  have hd1 := le_of_mul_le_mul_right (show d * height x y ≤ 1 * height x y by
    simpa only [one_mul] using hmin) hpos
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  change (↑(Int.gcd q c) : ℤ) ≤ 1 at hd1
  unfold d at hd
  omega

/-- A short direction and one hit imply (8), without assuming that
the shortest vector or the hit is primitive in the ambient plane. -/
theorem shortest_hit (hs : shortest D j q c) (hq : 0 < q)
    (hj : IsCoprime j D) (hE : IsCoprime E D) (hg : 0 < E*j-D*n)
    (hl : height q c * (|E-D|+|E*j-D*n|) < D) :
    c ≠ 0 ∧ IsCoprime q c ∧ IsCoprime (q*c) D ∧ q*j ≡ c [ZMOD D] ∧
      ∃ t : ℤ, E-D = q*t ∧ E*j-D*n = c*t ∧ IsCoprime t D := by
  have hr : IsCoprime (E-D) D := cop_res hE ⟨1,by ring⟩
  have hu : IsCoprime (E*j-D*n) D := cop_res (hE.mul_left hj) ⟨n,by ring⟩
  have hgrid := hit_grid D E j n
  have he := collinear hs.1 hgrid (lt_of_le_of_lt
    (add_le_add (mul_le_mul_of_nonneg_right (le_max_left |q| |c|) (abs_nonneg _))
       (mul_le_mul_of_nonneg_right (le_max_right |q| |c|) (abs_nonneg _)))
    (by unfold height at hl; rwa [← mul_add,add_comm]))
  have hp := primitive hs hq hgrid hr he
  obtain ⟨t,ht,ht'⟩ := line_multiple hp hq.ne' he
  rw [ht] at hr
  rw [ht'] at hu hg
  have hmod : q*j ≡ c [ZMOD D] := (Int.modEq_iff_dvd.mpr hs.1).symm
  exact ⟨(left_ne_zero_of_mul hg.ne'),hp,hr.of_mul_left_left.mul_left hu.of_mul_left_left,
    hmod,t,ht,ht',hr.of_mul_left_right⟩

private theorem numerator_coprime {t : ℤ} (hE : IsCoprime E D) (ht : E-D = q*t)
    (he : E*j-D*n = c*t) : IsCoprime n E ↔ IsCoprime c E := by
  constructor
  · intro hn
    have hct : IsCoprime (c*t) E := cop_res (hE.symm.mul_left hn).neg_left
      ⟨-j, by linarith only [he]⟩
    exact hct.of_mul_left_left
  · intro hc
    have ht' : IsCoprime (q*t) E := cop_res hE.symm.neg_left
      ⟨-1,by linarith only [ht]⟩
    have hdn : IsCoprime (D*n) E := cop_res (hc.mul_left ht'.of_mul_left_right).neg_left
      ⟨-j,by linarith only [he]⟩
    exact hdn.of_mul_left_right

/-- Fixed primitive direction criterion (9). All bounds are integral and
the interval is open on the left and closed on the right. -/
theorem hit_iff {L U : ℤ} (hq : 0 < q) (hp : IsCoprime q c)
    (hgrid : grid D j q c)
    (hL : 0 ≤ L) (hl : q*U + |c| * |E-D| < D) :
    (∃ n : ℤ, IsCoprime E D ∧ IsCoprime n E ∧ L < E*j-D*n ∧ E*j-D*n ≤ U) ↔
    E ≡ D [ZMOD q] ∧ IsCoprime E (c*D) ∧ q*L < c*(E-D) ∧ c*(E-D) ≤ q*U := by
  constructor
  · rintro ⟨n,hE,hn,hlo,hhi⟩
    have he := collinear hgrid (hit_grid D E j n) (by
      rw [abs_of_pos hq,abs_of_pos (hL.trans_lt hlo)]
      exact lt_of_le_of_lt (add_le_add_left (mul_le_mul_of_nonneg_left hhi hq.le) _) hl)
    obtain ⟨t,ht,ht'⟩ := line_multiple hp hq.ne' he
    refine ⟨(Int.modEq_iff_dvd.mpr (show q ∣ E-D from ⟨t,ht⟩)).symm,
      ((numerator_coprime hE ht ht').mp hn).symm.mul_right hE,?_,?_⟩
    · rw [← he]
      exact mul_lt_mul_of_pos_left hlo hq
    · rw [← he]
      exact mul_le_mul_of_nonneg_left hhi hq.le
  · rintro ⟨hmod,hE,hlo,hhi⟩
    obtain ⟨t,ht⟩ := Int.modEq_iff_dvd.mp hmod.symm
    have hd : D ∣ E*j-c*t := by
      rw [show E*j-c*t = D*j + (q*j-c)*t by linarith only [congrArg (· * j) ht]]
      exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left hgrid _)
    obtain ⟨n,hn⟩ := hd
    have he : E*j-D*n = c*t := by linarith only [hn]
    have hqg : c*(E-D) = q*(E*j-D*n) := by rw [he,ht]; ring
    have hED := hE.of_mul_right_right
    refine ⟨n,hED,(numerator_coprime hED ht he).mpr hE.of_mul_right_left.symm,?_,?_⟩
    · rw [hqg] at hlo
      exact lt_of_mul_lt_mul_left hlo hq.le
    · rw [hqg] at hhi
      exact le_of_mul_le_mul_left hhi hq

/-- The residue in (8) is a unit. -/
theorem unit_of_grid (hgrid : grid D j q c) (hc : IsCoprime c D) :
    IsCoprime q D ∧ IsCoprime j D := by
  have h : IsCoprime (q*j) D := cop_res hc (by
    rw [← neg_sub]
    exact dvd_neg.mpr hgrid)
  exact ⟨h.of_mul_left_left,h.of_mul_left_right⟩

theorem height_scale (q c t : ℤ) :
    height (q*t) (c*t) = |t| * height q c := by
  unfold height
  rw [mul_abs,mul_abs,mul_max_of_nonneg _ _ (abs_nonneg t),mul_comm |q|,mul_comm |c|]

private theorem bound (q c r g : ℤ) :
    |q| * |g| + |c| * |r| ≤ 2 * height q c * height r g := by
  have hq : |q| ≤ height q c := le_max_left ..
  have hc : |c| ≤ height q c := le_max_right ..
  have hr : |r| ≤ height r g := le_max_left ..
  have hg : |g| ≤ height r g := le_max_right ..
  rw [two_mul,add_mul]
  exact add_le_add (mul_le_mul hq hg (abs_nonneg _) ((abs_nonneg _).trans hq))
    (mul_le_mul hc hr (abs_nonneg _) ((abs_nonneg _).trans hc))

/-- A fixed primitive direction is shortest once the grid is large. -/
theorem shortest_of_fixed (hq : 0 < q) (hp : IsCoprime q c)
    (hgrid : grid D j q c) (hl : 2 * height q c ^ 2 < D) :
    shortest D j q c := by
  refine ⟨hgrid,.inl hq.ne',?_⟩
  intro r g hr hne
  by_contra! hlt
  have hpos : 0 ≤ height q c := (abs_nonneg _).trans (le_max_left ..)
  have he := collinear hgrid hr ((bound q c r g).trans_lt (by
    rw [sq,← mul_assoc] at hl
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hlt.le (by positivity)) hl))
  obtain ⟨t,rfl,rfl⟩ := line_multiple hp hq.ne' he
  have ht : t ≠ 0 := by
    intro h0
    simp [h0] at hne
  rw [height_scale] at hlt
  exact hlt.not_ge (le_mul_of_one_le_left hpos (show (1:ℤ) ≤ |t| from abs_pos.mpr ht))

/-- Two bounded primitive directions with positive first coordinates
cannot give the same residue on a sufficiently large grid. -/
theorem unique_direction (hq : 0 < q) (hr : 0 < r)
    (hqc : IsCoprime q c) (hrg : IsCoprime r g)
    (h₁ : grid D j q c) (h₂ : grid D j r g)
    (hl : 2 * height q c * height r g < D) : q = r ∧ c = g := by
  have he := collinear h₁ h₂ ((bound q c r g).trans_lt hl)
  have hd : q ∣ r := hqc.dvd_of_dvd_mul_left ⟨g,he.symm⟩
  have hd' : r ∣ q := hrg.dvd_of_dvd_mul_left ⟨c,by linarith only [he]⟩
  have hqr := le_antisymm (Int.le_of_dvd hr hd) (Int.le_of_dvd hq hd')
  refine ⟨hqr,mul_left_cancel₀ hq.ne' ?_⟩
  rw [← hqr] at he
  linarith only [he]

theorem exists_shortest (D j : ℤ) : ∃ q c, shortest D j q c := by
  classical
  let P (m : ℕ) := ∃ q c, grid D j q c ∧ (q ≠ 0 ∨ c ≠ 0) ∧ (height q c).toNat = m
  have hex : ∃ m, P m := ⟨_,1,j,⟨0,by ring⟩,.inl one_ne_zero,rfl⟩
  obtain ⟨q,c,hg,hne,hm⟩ := Nat.find_spec hex
  refine ⟨q,c,hg,hne,?_⟩
  intro r g hgrid hrg
  have hmin := Nat.find_min' hex (show P (height r g).toNat from ⟨r,g,hgrid,hrg,rfl⟩)
  have hpos : 0 ≤ height r g := (abs_nonneg _).trans (le_max_left ..)
  omega

/-- A shortest vector of height less than the modulus can be oriented
to have positive first coordinate. -/
theorem orient_shortest (hs : shortest D j q c) (hl : height q c < D) :
    ∃ q' c', shortest D j q' c' ∧ 0 < q' ∧ height q' c' = height q c := by
  rcases lt_trichotomy q 0 with hq | hq | hq
  · have he : height (-q) (-c) = height q c := by simp [height]
    refine ⟨-q,-c,⟨?_,.inl (neg_ne_zero.mpr hq.ne),?_⟩,neg_pos.mpr hq,he⟩
    · unfold grid
      rw [show -q*j- -c = -(q*j-c) by ring]
      exact dvd_neg.mpr hs.1
    · rw [he]
      exact hs.2.2
  · have h₁ : grid D j 1 j := ⟨0,by ring⟩
    have hc := collinear hs.1 h₁ (by
      rw [abs_of_pos (show (0:ℤ) < 1 by decide)]
      simpa [hq] using (lt_of_le_of_lt (le_max_right |q| |c|) hl))
    have hn := hs.2.1
    simp [hq] at hc hn
    omega
  · exact ⟨q,c,hs,hq,rfl⟩

/-- Finite box version of the small-minimum regime, with B bounding
both coordinates of every hit. -/
theorem shortest_hit_box {B : ℤ} (hs : shortest D j q c) (hq : 0 < q)
    (hj : IsCoprime j D) (hE : IsCoprime E D) (hg : 0 < E*j-D*n)
    (hr : |E-D| ≤ B) (hgap : E*j-D*n ≤ B) (hl : 2 * height q c * B < D) :
    c ≠ 0 ∧ IsCoprime q c ∧ IsCoprime (q*c) D ∧ q*j ≡ c [ZMOD D] ∧
      ∃ t : ℤ, E-D = q*t ∧ E*j-D*n = c*t ∧ IsCoprime t D := by
  apply shortest_hit hs hq hj hE hg
  rw [abs_of_pos hg]
  have hpos : 0 ≤ height q c := (abs_nonneg _).trans (le_max_left ..)
  have hb := mul_le_mul_of_nonneg_left (add_le_add hr hgap) hpos
  linarith only [hb,hl]

end GrossCrossings.Directional.RareDirection
