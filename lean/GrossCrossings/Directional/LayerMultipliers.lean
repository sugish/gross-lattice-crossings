import GrossCrossings.Directional.MarkedClasses
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.NormNum

/-!
# The nontrivial multiplier at level 4ℓ

For ℓ an odd prime the solutions of z² = 1 modulo 8ℓ induce just
two classes of multipliers up to sign modulo 4ℓ. The nontrivial one
pairs every centered positive unit t with 2ℓ-t. Consequently the
parallel shortest lifts of a full mark and its partner have a short
list of possible ratios. This does not use a distributional input.
-/

namespace GrossCrossings.Directional.LayerMultipliers

open GrossCrossings.Directional.MarkedClasses

variable {ℓ z t l : ℤ}

private theorem odd_unit (ht : IsCoprime t (4*ℓ)) : t % 2 = 1 := by
  by_contra h
  obtain ⟨u,hu⟩ : 2 ∣ t := by omega
  obtain ⟨x,y,e⟩ := ht
  have bad : (2 : ℤ) ∣ 1 := by
    refine ⟨x*u + 2*y*ℓ, ?_⟩
    rw [hu] at e
    linear_combination -e
  omega

theorem root_unit (hz : z^2 ≡ 1 [ZMOD 8*ℓ]) : IsCoprime z (4*ℓ) := by
  obtain ⟨u,hu⟩ := Int.modEq_iff_dvd.mp hz
  refine ⟨z,2*u,?_⟩
  linear_combination -hu

private theorem root_plus (hℓ : ℓ % 2 = 1) (ho : z % 2 = 1) (hd : ℓ ∣ z - 1) :
    z ≡ 1 [ZMOD 4*ℓ] ∨ z ≡ -(2*ℓ-1) [ZMOD 4*ℓ] := by
  obtain ⟨n,hn⟩ := hd
  have he : 2 ∣ ℓ*n := by omega
  have h2 : (2 : ℤ) ∣ n := (Int.prime_two.dvd_or_dvd he).resolve_left (by omega)
  obtain ⟨j,hj⟩ := h2
  let i := j/2
  rcases (show j = 2*i ∨ j = 2*i+1 by dsimp [i]; omega) with hi | hi
  · left
    refine Int.modEq_iff_dvd.mpr ⟨-i,?_⟩
    rw [hj, hi] at hn
    linear_combination -hn
  · right
    refine Int.modEq_iff_dvd.mpr ⟨-i-1,?_⟩
    rw [hj, hi] at hn
    linear_combination -hn

private theorem square_lift {x y : ℤ} (h : x ≡ y [ZMOD 4*ℓ]) :
    x^2 ≡ y^2 [ZMOD 8*ℓ] := by
  obtain ⟨n, hn⟩ := Int.modEq_iff_dvd.mp h
  refine Int.modEq_iff_dvd.mpr ⟨n*(x+2*ℓ*n),?_⟩
  rw [show y = x+4*ℓ*n by linarith]
  ring

theorem multiplier_root (hℓ : ℓ % 2 = 1) : (2*ℓ-1)^2 ≡ 1 [ZMOD 8*ℓ] := by
  obtain ⟨i,hi⟩ : 2 ∣ ℓ-1 := by omega
  refine Int.modEq_iff_dvd.mpr ⟨-i,?_⟩
  linear_combination -4*ℓ*hi

/-- Each of the four residues is a root, independent of the chosen lift. -/
theorem roots_iff (hp : Prime ℓ) (hℓ : ℓ % 2 = 1) :
    z^2 ≡ 1 [ZMOD 8*ℓ] ↔
      z ≡ 1 [ZMOD 4*ℓ] ∨ z ≡ -1 [ZMOD 4*ℓ] ∨
      z ≡ 2*ℓ-1 [ZMOD 4*ℓ] ∨ z ≡ -(2*ℓ-1) [ZMOD 4*ℓ] := by
  constructor
  · intro hz
    have ho := odd_unit (root_unit hz)
    have hd : ℓ ∣ (1-z)*(1+z) := by
      rw [show (1-z)*(1+z)=1-z^2 by ring]
      exact (dvd_mul_left ℓ 8).trans (Int.modEq_iff_dvd.mp hz)
    rcases hp.dvd_or_dvd hd with h | h
    · have hd' : ℓ ∣ z-1 := by rwa [← neg_sub, dvd_neg]
      rcases root_plus hℓ ho hd' with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inr (Or.inr e))
    · have hd' : ℓ ∣ -z-1 := by rwa [show -z-1 = -(1+z) by ring, dvd_neg]
      rcases root_plus hℓ (show (-z) % 2 = 1 by omega) hd' with e | e
      · right; left; simpa only [neg_neg] using e.neg
      · right; right; left; simpa only [neg_neg] using e.neg
  · rintro (h | h | h | h)
    · simpa using square_lift h
    · simpa using square_lift h
    · exact (square_lift h).trans (multiplier_root hℓ)
    · have e := square_lift h
      rw [neg_sq] at e
      exact e.trans (multiplier_root hℓ)

private theorem centered_eq (ht : 0 < t) (ht' : t < 2*ℓ) (hl : |l| < 2*ℓ)
    (hc : l ≡ (2*ℓ-1)*t [ZMOD 4*ℓ]) (ho : t % 2 = 1) : l = 2*ℓ-t := by
  obtain ⟨i,hi⟩ : 2 ∣ t-1 := by omega
  have e : (2*ℓ-1)*t ≡ 2*ℓ-t [ZMOD 4*ℓ] := by
    refine Int.modEq_iff_dvd.mpr ⟨-i,?_⟩
    linear_combination -2*ℓ*hi
  have hd := Int.modEq_iff_dvd.mp (hc.trans e)
  rw [abs_lt] at hl
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  omega

theorem paired_coefficients (ht : 0 < t) (ht' : t < 2*ℓ) (hl : |l| < 2*ℓ)
    (hunit : IsCoprime t (4*ℓ)) (hc : l ≡ z*t [ZMOD 4*ℓ])
    (hz : z ≡ 2*ℓ-1 [ZMOD 4*ℓ] ∨ z ≡ -(2*ℓ-1) [ZMOD 4*ℓ]) :
    |l| = 2*ℓ-t := by
  rcases hz with h | h
  · have e := centered_eq ht ht' hl (hc.trans (h.mul_right t)) (odd_unit hunit)
    rw [e, abs_of_pos (by omega : 0 < 2*ℓ-t)]
  · have hn := (hc.trans (h.mul_right t)).neg
    rw [neg_mul, neg_neg] at hn
    have e := centered_eq ht ht' (by rw [abs_neg]; exact hl : |-l| < 2*ℓ) hn (odd_unit hunit)
    rw [← abs_neg l, e, abs_of_pos (by omega : 0 < 2*ℓ-t)]

private theorem small_odd {s : ℤ} (hℓ : 1 < ℓ) (ht : 0 < t) (hs : 0 < s)
    (hu : IsCoprime t (4*ℓ)) (hv : IsCoprime s (4*ℓ)) (he : s = 2*ℓ-t) :
    0 < min t s ∧ min t s < ℓ ∧ min t s % 2 = 1 := by
  have hx : t ≠ ℓ := by
    intro e
    obtain ⟨x,y,h⟩ := hu
    rw [e] at h
    have hd : ℓ ∣ 1 := ⟨x+4*y,by linear_combination -h⟩
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
    omega
  have := odd_unit hu
  have := odd_unit hv
  omega

theorem parallel_ratio {q u v : Vec} {H : Vec → ℝ} (hℓ : 1 < ℓ)
    (hz : z ≡ 2*ℓ-1 [ZMOD 4*ℓ] ∨ z ≡ -(2*ℓ-1) [ZMOD 4*ℓ])
    (huZ : IsCoprime z (4*ℓ)) (hq : Full (4*ℓ) q)
    (hh : ∀ (j : ℤ) (w : Vec), H (j • w) = (j : ℝ)^2 * H w)
    (hpos : ∀ w, w ≠ 0 → 0 < H w)
    (hu : Shortest (4*ℓ) H q u) (hv : Shortest (4*ℓ) H (z • q) v)
    (hp : u.1*v.2 = u.2*v.1) :
    ∃ r : ℤ, 0 < r ∧ r < ℓ ∧ r % 2 = 1 ∧
      max (H u) (H v) / min (H u) (H v) = (2*(ℓ:ℝ)-r)^2 / (r:ℝ)^2 := by
  have hn : 2 < 4*ℓ := by omega
  have h0 := hq.ne hn hu.1
  obtain ⟨w,t,l,_,rfl,rfl,hut,hul,ht,ht',hl,hl',hc⟩ := parallel hn hq huZ hh hpos hu hv hp
  have hw : 0 < H w := hpos w (by
    intro e
    apply h0
    rw [e]
    exact Prod.ext (mul_zero t) (mul_zero t))
  have he := paired_coefficients ht (by omega) (by omega) hut hc hz
  have hul' : IsCoprime |l| (4*ℓ) := by
    rcases le_total 0 l with h | h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_nonpos h]
      exact hul.neg_left
  obtain ⟨ha,hb,hc'⟩ := small_odd hℓ ht hl hut hul' he
  refine ⟨min t |l|,ha,hb,hc',?_⟩
  have hc2 : (l:ℝ)^2 = ((|l|:ℤ):ℝ)^2 := by
    exact_mod_cast (sq_abs l).symm
  rw [hh, hh, hc2]
  rcases le_total t |l| with h | h
  · rw [min_eq_left h]
    have hu : (t:ℝ)^2 ≤ ((|l| : ℤ):ℝ)^2 := by
      exact_mod_cast (show t^2 ≤ |l|^2 by nlinarith)
    have hh' := mul_le_mul_of_nonneg_right hu hw.le
    rw [max_eq_right hh', min_eq_left hh', mul_div_mul_right _ _ hw.ne', he]
    push_cast
    rfl
  · rw [min_eq_right h]
    have hu : ((|l| : ℤ):ℝ)^2 ≤ (t:ℝ)^2 := by
      exact_mod_cast (show |l|^2 ≤ t^2 by nlinarith)
    have hh' := mul_le_mul_of_nonneg_right hu hw.le
    rw [max_eq_left hh', min_eq_right hh', mul_div_mul_right _ _ hw.ne']
    have he' : (t:ℝ) = 2*(ℓ:ℝ)-((|l| : ℤ):ℝ) := by exact_mod_cast (show t = 2*ℓ-|l| by omega)
    rw [he']

variable {q u v : Vec} {H : Vec → ℝ}

/-- Deduce the short list for any nontrivial solution of the layer congruence. -/
theorem parallel_root_ratio (hp : Prime ℓ) (hℓ : 1 < ℓ) (ho : ℓ % 2 = 1)
    (hz : z^2 ≡ 1 [ZMOD 8*ℓ]) (hpz : ¬ z ≡ 1 [ZMOD 4*ℓ]) (hmz : ¬ z ≡ -1 [ZMOD 4*ℓ])
    (hq : Full (4*ℓ) q)
    (hh : ∀ (j : ℤ) (w : Vec), H (j • w) = (j : ℝ)^2 * H w)
    (hpos : ∀ w, w ≠ 0 → 0 < H w)
    (hu : Shortest (4*ℓ) H q u) (hv : Shortest (4*ℓ) H (z • q) v)
    (hpar : u.1*v.2 = u.2*v.1) :
    ∃ r : ℤ, 0 < r ∧ r < ℓ ∧ r % 2 = 1 ∧
      max (H u) (H v) / min (H u) (H v) = (2*(ℓ:ℝ)-r)^2 / (r:ℝ)^2 := by
  have h := (((roots_iff hp ho).mp hz).resolve_left hpz).resolve_left hmz
  exact parallel_ratio hℓ h (root_unit hz) hq hh hpos hu hv hpar

/-- At k = 6 the only parallel ratio is 25. -/
theorem level_twelve (hq : Full 12 q)
    (hh : ∀ (j : ℤ) (w : Vec), H (j • w) = (j : ℝ)^2 * H w)
    (hpos : ∀ w, w ≠ 0 → 0 < H w)
    (hu : Shortest 12 H q u) (hv : Shortest 12 H ((5:ℤ) • q) v)
    (hpar : u.1*v.2 = u.2*v.1) :
    max (H u) (H v) / min (H u) (H v) = 25 := by
  obtain ⟨r,hr,hr',ho,e⟩ := parallel_ratio (ℓ := 3) (z := 5) (by decide)
    (Or.inl (by decide)) (root_unit (by decide)) hq hh hpos hu hv hpar
  rw [show r = 1 by omega] at e
  norm_num at e
  exact e

/-- At k = 10 the parallel ratios are confined to 81 and 49/9. -/
theorem level_twenty (hq : Full 20 q)
    (hh : ∀ (j : ℤ) (w : Vec), H (j • w) = (j : ℝ)^2 * H w)
    (hpos : ∀ w, w ≠ 0 → 0 < H w)
    (hu : Shortest 20 H q u) (hv : Shortest 20 H ((9:ℤ) • q) v)
    (hpar : u.1*v.2 = u.2*v.1) :
    max (H u) (H v) / min (H u) (H v) = 81 ∨
    max (H u) (H v) / min (H u) (H v) = 49 / 9 := by
  obtain ⟨r,hr,hr',ho,e⟩ := parallel_ratio (ℓ := 5) (z := 9) (by decide)
    (Or.inl (by decide)) (root_unit (by decide)) hq hh hpos hu hv hpar
  rcases (show r = 1 ∨ r = 3 by omega) with h | h
  · left
    rw [h] at e
    norm_num at e
    exact e
  · right
    rw [h] at e
    norm_num at e
    exact e

/-- Two indices in the short half cannot give the same ratio. -/
theorem ratio_strict {r s : ℤ} (hr : 0 < r) (hrs : r < s) (hs : s < ℓ) :
    (2*(ℓ:ℝ)-s)^2 / (s:ℝ)^2 < (2*(ℓ:ℝ)-r)^2 / (r:ℝ)^2 := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hs' : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hrs' : (r:ℝ) < s := by exact_mod_cast hrs
  have hℓ' : (s:ℝ) < ℓ := by exact_mod_cast hs
  have hpos : 0 < (2*(ℓ:ℝ)-s)/s := div_pos (by linarith) hs'
  have hlt : (2*(ℓ:ℝ)-s)/s < (2*(ℓ:ℝ)-r)/r := by
    apply (div_lt_div_iff₀ hs' hr').mpr
    nlinarith only [mul_pos (show (0:ℝ) < ℓ by linarith) (sub_pos.mpr hrs')]
  rw [← div_pow, ← div_pow]
  nlinarith only [hpos,hlt]

end GrossCrossings.Directional.LayerMultipliers
