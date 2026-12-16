import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two binary blocks with first coefficient six

In the notation of the short-axis calculation take a = 6, v = 0.
The polar matrix has rows (12,w,0), (w,2b,u), (0,u,2c).
Write D = 24b - w² and p = Dc - 6u². We work in integer coordinates
and call x = 0 the common plane. No primality is required for the bounds.
-/
namespace GrossCrossings.Directional

def sixForm (b w x y : ℤ) := b*x^2 - w*x*y + 6*y^2

/-- The adjugate norm for the indicated polar matrix. -/
def sixNorm (D b w c u x y z : ℤ) :=
  (4*b*c-u^2)*x^2 - 4*w*c*x*y + 24*c*y^2 +
    2*w*u*x*z - 24*u*y*z + D*z^2

theorem six_common_plane (D b w B W c u y z : ℤ) :
    sixNorm D b w c u 0 y z = sixNorm D B W c u 0 y z := by
  simp [sixNorm]

theorem six_complete {D b w p c u : ℤ}
    (hD : D = 24*b - w^2) (hp : p = D*c - 6*u^2) (x y z : ℤ) :
    D * sixNorm D b w c u x y z =
      4*p*sixForm b w x y + (D*z + w*u*x - 12*u*y)^2 := by
  rw [hp, hD]
  unfold sixNorm sixForm
  ring

private theorem six_sq_ge (y : ℤ) : y ≤ y^2 ∧ -y ≤ y^2 := by
  rcases lt_trichotomy y 0 with hy | hy | hy
  · have h : y ≤ -1 := by omega
    constructor <;> nlinarith [mul_nonneg_of_nonpos_of_nonpos hy.le
      (show y + 1 ≤ 0 by omega)]
  · simp [hy]
  · have h : 1 ≤ y := by omega
    constructor <;> nlinarith [mul_nonneg hy.le (show 0 ≤ y - 1 by omega)]

/-- Only the two signed unit vectors minimize F outside x = 0.
For w = 1 the next value is at least b + 5. -/
theorem six_form_gap {D b w x y : ℤ} (hbig : 300 < D)
    (hD : D = 24*b - w^2) (hw : w = 1 ∨ w = 5) (hx : x ≠ 0) :
    ((x = 1 ∨ x = -1) ∧ y = 0 ∧ sixForm b w x y = b) ∨
      b + (6-w) ≤ sixForm b w x y := by
  by_cases hunit : x = 1 ∨ x = -1
  · by_cases hy : y = 0
    · exact Or.inl ⟨hunit, hy, by rcases hunit with rfl | rfl <;> simp [sixForm, hy]⟩
    right
    have h1 : 1 ≤ y^2 := by have := sq_pos_of_ne_zero hy; omega
    obtain ⟨h2,h3⟩ := six_sq_ge y
    rcases hunit with rfl | rfl <;> rcases hw with rfl | rfl <;>
      unfold sixForm <;> linarith only [h1,h2,h3]
  right
  have h4 : 4 ≤ x^2 := by
    have h2 : x ≤ -2 ∨ 2 ≤ x := by omega
    rcases h2 with h | h <;> nlinarith
  have he : 24*sixForm b w x y = D*x^2 + (12*y-w*x)^2 := by
    rw [hD]
    unfold sixForm
    ring
  have ht := mul_le_mul_of_nonneg_left h4 (show 0 ≤ D by omega)
  have hs := sq_nonneg (12*y-w*x)
  rcases hw with rfl | rfl <;> linarith only [he, hD, ht, hbig, hs]

theorem six_lower {D b w p c u x : ℤ} (hbig : 300 < D)
    (hD : D = 24*b - w^2) (hw : w = 1 ∨ w = 5)
    (hp : p = D*c - 6*u^2) (hp0 : 0 < p) (hx : x ≠ 0) (y z : ℤ) :
    4*p*b ≤ D*sixNorm D b w c u x y z := by
  have hb : b ≤ sixForm b w x y := by
    rcases six_form_gap (y := y) hbig hD hw hx with h | h
    · exact h.2.2.ge
    · omega
  rw [six_complete hD hp]
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left hb (by omega)) (sq_nonneg _)

theorem six_center {D : ℤ} (hd : 0 < D) (t : ℤ) :
    ∃ z : ℤ, -D ≤ 2*(D*z+t) ∧ 2*(D*z+t) ≤ D := by
  refine ⟨-((t + D/2)/D), ?_⟩
  have hr := Int.emod_nonneg (t + D/2) hd.ne'
  have hl := Int.emod_lt_of_pos (t + D/2) hd
  rw [Int.emod_def] at hr hl
  rw [mul_neg]
  omega

/-- The upper witness is primitive since its first coordinate is one. -/
theorem six_upper {D b w p c u : ℤ} (hd : 0 < D)
    (hD : D = 24*b - w^2) (hp : p = D*c - 6*u^2) :
    ∃ z : ℤ, -D ≤ 2*(D*z+w*u) ∧ 2*(D*z+w*u) ≤ D ∧
      4*D*sixNorm D b w c u 1 0 z ≤ 16*p*b + D^2 := by
  obtain ⟨z,hl,hr⟩ := six_center hd (w*u)
  refine ⟨z,hl,hr,?_⟩
  have he := six_complete hD hp 1 0 z
  simp only [sixForm, one_pow, mul_one, mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0),
    add_zero] at he
  have hs := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)
  linarith only [he, hs]

/-- For p > D²/16 the first block has a primitive off-plane witness
strictly shorter than every off-plane vector of the second block. -/
theorem six_separation {D b p c u : ℤ} (hbig : 300 < D)
    (hD : D = 24*b - 1) (hp : p = D*c - 6*u^2) (hsize : D^2 < 16*p) :
    ∃ z : ℤ, ∀ x y t : ℤ, x ≠ 0 →
      sixNorm D b 1 c u 1 0 z < sixNorm D (b+1) 5 c u x y t := by
  have h1 : D = 24*b - 1^2 := by linarith
  have h5 : D = 24*(b+1) - 5^2 := by linarith
  have hp0 : 0 < p := by have := sq_nonneg D; omega
  obtain ⟨z,_,_,hup⟩ := six_upper (by omega : 0 < D) h1 hp
  refine ⟨z, ?_⟩
  intro x y t hx
  have hlo := six_lower hbig h5 (.inr rfl) hp hp0 hx y t
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ D by omega)
  linarith only [hup,hlo,hsize]

private theorem six_center_le {D t : ℤ} (hd : 0 < D)
    (hl : -D ≤ 2*t) (hr : 2*t ≤ D) (j : ℤ) :
    t^2 ≤ (t+D*j)^2 := by
  rcases lt_trichotomy j 0 with hj | hj | hj
  · have he := mul_le_mul_of_nonneg_left (show j ≤ -1 by omega) hd.le
    have hs := mul_nonneg_of_nonpos_of_nonpos (show D*j ≤ 0 by linarith)
      (show 2*t+D*j ≤ 0 by linarith)
    linarith only [hs]
  · simp [hj]
  · have he := mul_le_mul_of_nonneg_left (show 1 ≤ j by omega) hd.le
    have hs := mul_nonneg (show 0 ≤ D*j by linarith)
      (show 0 ≤ 2*t+D*j by linarith)
    linarith only [hs]

theorem six_minimum {D b w p c u : ℤ} (hbig : 300 < D)
    (hD : D = 24*b - w^2) (hw : w = 1 ∨ w = 5)
    (hp : p = D*c - 6*u^2) (hsize : D^2 < 16*p) :
    ∃ z : ℤ, 4*p*b ≤ D*sixNorm D b w c u 1 0 z ∧
      4*D*sixNorm D b w c u 1 0 z ≤ 16*p*b + D^2 ∧
      ∀ x y t : ℤ, x ≠ 0 →
        sixNorm D b w c u 1 0 z ≤ sixNorm D b w c u x y t := by
  have hd : 0 < D := by omega
  have hp0 : 0 < p := by have := sq_nonneg D; omega
  obtain ⟨z,hl,hr,hu⟩ := six_upper hd hD hp
  refine ⟨z,six_lower hbig hD hw hp hp0 (by decide : (1 : ℤ) ≠ 0) 0 z,hu,?_⟩
  intro x y t hx
  apply le_of_mul_le_mul_left _ hd
  rw [six_complete hD hp x y t]
  rcases six_form_gap (y := y) hbig hD hw hx with h | h
  · obtain ⟨hx',rfl,he⟩ := h
    rw [six_complete hD hp, he]
    simp only [sixForm, one_pow, mul_one, mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0),
      add_zero]
    apply add_le_add_right
    rcases hx' with rfl | rfl
    · have hmin := six_center_le hd hl hr (t-z)
      linarith only [hmin]
    · have hmin := six_center_le hd hl hr (-t-z)
      linarith only [hmin]
  · have hf : b+1 ≤ sixForm b w x y := by omega
    have ht := mul_le_mul_of_nonneg_left hf (show 0 ≤ 4*p by omega)
    linarith only [hu, ht, hsize, sq_nonneg (D*t+w*u*x-12*u*y)]

private theorem six_square_gap {p : ℕ} {r t : ℤ}
    (hp : p.Prime) (hbig : 24 < (p : ℤ)) (hr : r^2 < 4*(p : ℤ)) :
    t^2 ≠ 4*(p : ℤ) + r^2 := by
  intro ht
  have hp0 : 0 < (p : ℤ) := by omega
  have hp2 := mul_lt_mul_of_pos_right hbig hp0
  have aux : ∀ v : ℤ, v^2 < (p : ℤ)^2 → (p : ℤ) ∣ v → v = 0 := by
    intro v hv hd
    have hl : -(p : ℤ) < v := by
      by_contra! hn
      nlinarith [mul_nonneg_of_nonpos_of_nonpos (show v+(p : ℤ) ≤ 0 by omega)
        (show v-(p : ℤ) ≤ 0 by omega)]
    have hu : v < (p : ℤ) := by
      by_contra! hn
      nlinarith [mul_nonneg (show 0 ≤ v+(p : ℤ) by omega) (show 0 ≤ v-(p : ℤ) by omega)]
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  have hd : (p : ℤ) ∣ (t-r)*(t+r) := ⟨4, by linarith only [ht]⟩
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd with h | h
  · have he := aux (t-r) (by linarith only [hp2, ht, hr, sq_nonneg (t+r)]) h
    rw [sub_eq_zero.mp he] at ht
    linarith
  · have he := aux (t+r) (by linarith only [hp2, ht, hr, sq_nonneg (t-r)]) h
    have he' : t = -r := by omega
    rw [he'] at ht
    linarith

/-- A short lift from the w = 5 block is missed off the plane by w = 1.
This conclusion still allows representations in the common plane. -/
theorem six_five_missed {D b c u z : ℤ} {p : ℕ} (hprime : p.Prime)
    (hbig : 300 < D) (hD : D = 24*b - 1) (hp : (p : ℤ) = D*c - 6*u^2)
    (hsize : D^2 < 16*(p : ℤ)) (hshort : 4*(D*z+5*u)^2 ≤ D^2)
    (x y t : ℤ) (hx : x ≠ 0) :
    sixNorm D b 1 c u x y t ≠ sixNorm D (b+1) 5 c u 1 0 z := by
  have h1 : D = 24*b - 1^2 := by linarith
  have h5 : D = 24*(b+1) - 5^2 := by linarith
  have hlarge : 24 < (p : ℤ) := by nlinarith only [hbig, hsize]
  intro hn
  have he := six_complete h1 hp x y t
  rw [hn, six_complete h5 hp] at he
  have hb : sixForm (b+1) 5 1 0 = b+1 := by simp [sixForm]
  rw [hb] at he
  rcases six_form_gap (y := y) hbig h1 (.inl rfl) hx with h | h
  · rw [h.2.2] at he
    apply six_square_gap (r := D*z+5*u) (t := D*t+u*x-12*u*y)
      hprime hlarge (by linarith only [hshort,hsize])
    linarith only [he]
  · have ht := mul_le_mul_of_nonneg_left h (show 0 ≤ 4*(p : ℤ) by omega)
    linarith only [ht,he,hsize,hshort,hlarge,sq_nonneg (D*t+u*x-12*u*y)]

/-- For p congruent to -6 modulo D use u = 1, so z = 0 is a closest lift. -/
theorem six_unit_minimum {D b w p c : ℤ} (hbig : 300 < D)
    (hD : D = 24*b - w^2) (hw : w = 1 ∨ w = 5)
    (hp : p = D*c - 6) (hsize : D^2 < 16*p) :
    sixNorm D b w c 1 1 0 0 = 4*b*c-1 ∧ D*(4*b*c-1) = 4*p*b+w^2 ∧
    ∀ x y z : ℤ, x ≠ 0 → 4*b*c-1 ≤ sixNorm D b w c 1 x y z := by
  have hp' : p = D*c - 6*(1:ℤ)^2 := by linarith
  have hd : 0 < D := by omega
  have hv : D*(4*b*c-1) = 4*p*b+w^2 := by rw [hp, hD]; ring
  refine ⟨by simp [sixNorm], hv, ?_⟩
  obtain ⟨z,_,_,hmin⟩ := six_minimum hbig hD hw hp' hsize
  intro x y t hx
  apply le_trans _ (hmin x y t hx)
  apply le_of_mul_le_mul_left _ hd
  rw [hv, six_complete hD hp']
  have hs := six_center_le (t := w) hd (by omega) (by omega) z
  have hb : sixForm b w 1 0 = b := by simp [sixForm]
  rw [hb]
  linarith only [hs]

theorem six_unit_missed {D b c : ℤ} {p : ℕ} (hprime : p.Prime)
    (hbig : 300 < D) (hD : D = 24*b - 1) (hp : (p : ℤ) = D*c - 6)
    (hsize : D^2 < 16*(p : ℤ)) (x y t : ℤ) (hx : x ≠ 0) :
    sixNorm D b 1 c 1 x y t ≠ 4*(b+1)*c-1 := by
  have he := six_five_missed (c := c) (u := 1) (z := 0) hprime hbig hD
    (by linarith only [hp]) hsize (by nlinarith only [hbig]) x y t hx
  simpa only [sixNorm, one_pow, mul_one, mul_zero, zero_pow (by decide : 2 ≠ 0),
    sub_zero, add_zero] using he

end GrossCrossings.Directional
