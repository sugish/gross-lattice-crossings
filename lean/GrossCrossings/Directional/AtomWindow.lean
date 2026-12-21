import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recognizing an atom from the observed maximum

Section 1 of moving-offsets.md. Write x = A/b, with A = a*q and b ≤ 25.
The numerical argument uses D ≥ 36*x and D ≥ 756. The intended choice is
D = 36*ceil(x). The profile formula and the geometric bounds on omitted
directions are inputs. No asymptotic estimate on prime counts is used.
-/

namespace GrossCrossings.Directional.AtomWindow

noncomputable def target (A b : ℤ) : ℝ := ((A : ℝ) + b) / (6 * A)
noncomputable def score (d m : ℤ) : ℝ := 4 * (m : ℝ) / d

variable {A b d m : ℤ} {D p Z : ℝ}

/-- A nonzero cross difference is an integer of absolute value at least one. -/
theorem score_gap (hA : 0 < A) (hb : b ≤ 25) (hD : 36 * (A : ℝ) ≤ b * D)
    (hd : 0 < d) (hdD : (d : ℝ) ≤ D) (hne : score d m ≠ target A b) :
    6 / (25 * D^2) ≤ |score d m - target A b| := by
  have ha : (0 : ℝ) < A := by exact_mod_cast hA
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hD' := hd'.trans_le hdD
  have hb' : (b : ℝ) ≤ 25 := by exact_mod_cast hb
  let k : ℤ := 24 * A * m - (A + b) * d
  have he : score d m - target A b = (k : ℝ) / (6 * A * d) := by
    unfold score target k
    push_cast
    field_simp
    ring
  have hk : k ≠ 0 := by
    intro h
    apply hne
    apply sub_eq_zero.mp
    rw [he, h]
    simp
  have hk' : (1 : ℝ) ≤ |(k : ℝ)| := by
    have hk₀ : 0 < |k| := abs_pos.mpr hk
    exact_mod_cast (show (1 : ℤ) ≤ |k| by omega)
  have hbound := hD.trans (mul_le_mul_of_nonneg_right hb' hD'.le)
  rw [he, abs_div, abs_of_pos (show 0 < 6 * (A : ℝ) * d by positivity)]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_right hbound hd'.le,
    mul_le_mul_of_nonneg_left hdD hD'.le,
    mul_le_mul_of_nonneg_right hk' (sq_nonneg D)]

private theorem powers (hD : 756 ≤ D) (hp : (D+1)^4 ≤ p) :
    0 < p ∧ D^4 < p ∧ 2*D^3 < p := by
  have hd : 0 < D := by linarith
  have h4 : D^4 < p :=
    lt_of_lt_of_le (pow_lt_pow_left₀ (show D < D+1 by linarith) hd.le (by decide)) hp
  have h3 : 2*D^3 < p := by
    linarith only [h4, mul_le_mul_of_nonneg_right (show 2 ≤ D by linarith)
      (pow_nonneg hd.le 3)]
  exact ⟨lt_trans (by positivity) h4, h4, h3⟩

/-- The correction from a fixed profile is smaller than 1/(32 D²). -/
theorem profile_error {d T : ℝ} (hD : 756 ≤ D) (hp : (D+1)^4 ≤ p)
    (hd : 0 < d) (hdD : d ≤ D) (hT : 32*T^2 < d^3) :
    T^2 / (d*p) < 1 / (32*D^2) := by
  obtain ⟨hp₀,h4,_⟩ := powers hD hp
  have hD₀ := hd.trans_le hdD
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  have hs := pow_le_pow_left₀ hd.le hdD 2
  linarith only [mul_lt_mul_of_pos_right hT (sq_pos_of_pos hD₀),
    mul_le_mul_of_nonneg_right hs (mul_pos hd (sq_pos_of_pos hD₀)).le,
    mul_lt_mul_of_pos_left h4 hd]

/-- The volume estimate keeps the term d/p small even for d > 2D. -/
private theorem volume {d : ℝ} (hD : 756 ≤ D) (hp : (D+1)^4 ≤ p)
    (hv : 27*d^3 ≤ 256*p^2) : d / p < 2 / D := by
  obtain ⟨hp₀,_,h3⟩ := powers hD hp
  have hD₀ : 0 < D := by linarith
  apply (div_lt_div_iff₀ hp₀ hD₀).mpr
  by_contra! hbad
  have hc := pow_le_pow_left₀ (show 0 ≤ 2*p by positivity) hbad 3
  linarith only [hc, mul_le_mul_of_nonneg_right hv (pow_nonneg hD₀.le 3),
    mul_lt_mul_of_pos_right h3 (sq_pos_of_pos hp₀), pow_pos hp₀ 3]

/-- The margin remains strict at the nearest omitted axis D+1. -/
theorem omitted_axis {d : ℝ} (hD : 756 ≤ D) (hp : (D+1)^4 ≤ p)
    (hd : D+1 ≤ d) (hv : 27*d^3 ≤ 256*p^2) :
    1/6 + 6/d + d/p + 1/(5*D^2) < 1/6 + 6/D := by
  obtain ⟨hp₀,_,h3⟩ := powers hD hp
  have hD₀ : 0 < D := by linarith
  have hd₀ : 0 < d := by linarith
  by_cases h : d ≤ 2*D
  · have hm : 6/d ≤ 6/(D+1) := by
      apply (div_le_div_iff₀ hd₀ (by positivity)).mpr
      linarith only [hd]
    have he : d/p < 1/D^2 := by
      apply (div_lt_div_iff₀ hp₀ (by positivity)).mpr
      linarith only [h3, mul_le_mul_of_nonneg_right h (sq_nonneg D)]
    have hg : 6/(D+1) + 1/D^2 + 1/(5*D^2) < 6/D := by
      field_simp
      linarith
    linarith only [hm, he, hg]
  · have hm : 6/d < 3/D := by
      apply (div_lt_div_iff₀ hd₀ hD₀).mpr
      linarith only [h]
    have hg : 3/D + 2/D + 1/(5*D^2) < 6/D := by
      field_simp
      linarith
    linarith only [hm, volume hD hp hv, hg]

/-- Each profile below D occurs, with its uncorrected score a lower
bound for Z. For axes beyond floor(36*x) use the large-axis envelope.
The maximizing direction either separates by its minimum, has an exact
profile formula, or satisfies the volume and large-axis inequalities. -/
structure MaximumData (P : ℤ → ℤ → Prop) (A b : ℤ) (D p Z : ℝ) : Prop where
  range : ∀ d m, P d m → 0 < d ∧ (d : ℝ) ≤ D
  lower : ∀ d m, P d m → score d m ≤ Z
  envelope : ∀ d m, P d m → 36*A < b*d → score d m ≤ 1/6 + 6/(d : ℝ)
  maximum : Z ≤ D/p ∨
    (∃ (d m : ℤ) (T : ℝ), P d m ∧ 32*T^2 < (d : ℝ)^3 ∧
      Z = score d m + T^2 / (d*p)) ∨
    (∃ d : ℝ, D+1 ≤ d ∧ 27*d^3 ≤ 256*p^2 ∧ Z ≤ 1/6 + 6/d + d/p)

/-- For positive b, the integer cutoff d ≤ floor(36*x) is b*d ≤ 36*A. -/
def Wins (P : ℤ → ℤ → Prop) (A b : ℤ) : Prop :=
  (∃ d m, P d m ∧ b*d ≤ 36*A ∧ score d m = target A b) ∧
  ∀ d m, P d m → b*d ≤ 36*A → score d m ≤ target A b

variable {P : ℤ → ℤ → Prop}

private theorem eligible (hA : 0 < A) (data : MaximumData P A b D p Z)
    (hr : P d m) (hs : target A b ≤ score d m) : b*d ≤ 36*A := by
  by_contra! hn
  have ha : (0 : ℝ) < A := by exact_mod_cast hA
  have hd : (0 : ℝ) < d := by exact_mod_cast (data.range d m hr).1
  have hn' : 36*(A : ℝ) < b*d := by exact_mod_cast hn
  have h := hs.trans (data.envelope d m hr hn)
  unfold target at h
  field_simp at h
  linarith only [h, hn']

/-- If the observed ratio is near or above the target, a maximizing
profile belongs to the cutoff and has score at least the target. -/
theorem maximizing_profile (hA : 0 < A) (hb : b ≤ 25) (hD : 756 ≤ D)
    (hx : 36 * (A : ℝ) ≤ b * D) (hp : (D+1)^4 ≤ p)
    (data : MaximumData P A b D p Z) (hz : target A b < Z + 1/(5*D^2)) :
    ∃ d m, P d m ∧ b*d ≤ 36*A ∧ target A b ≤ score d m ∧
      Z < score d m + 1/(32*D^2) := by
  have ha : (0 : ℝ) < A := by exact_mod_cast hA
  have hD₀ : 0 < D := by linarith
  have hs : 1/6 + 6/D ≤ target A b := by
    unfold target
    field_simp
    linarith only [hx]
  rcases data.maximum with he | ⟨d,m,T,hr,ht,he⟩ | ⟨d,hd,hv,hu⟩
  · obtain ⟨hp₀,_,h3⟩ := powers hD hp
    have hsmall : D/p < 1/D^2 := by
      apply (div_lt_div_iff₀ hp₀ (by positivity)).mpr
      linarith only [h3, pow_pos hD₀ 3]
    have hg : 1/D^2 + 1/(5*D^2) < 6/D := by
      field_simp
      linarith
    linarith only [hs, hz, he, hsmall, hg]
  · obtain ⟨hd,hdD⟩ := data.range d m hr
    have ht' := profile_error hD hp (by exact_mod_cast hd) hdD ht
    have hu : Z < score d m + 1/(32*D^2) := by linarith only [he, ht']
    have hl : target A b ≤ score d m := by
      by_contra! hlt
      have gap := score_gap hA hb hx hd hdD hlt.ne
      rw [abs_of_neg (sub_neg.mpr hlt)] at gap
      have hg : 1/(5*D^2) + 1/(32*D^2) < 6/(25*D^2) := by
        field_simp
        norm_num
      linarith only [hz, hu, gap, hg]
    exact ⟨d,m,hr,eligible hA data hr hl,hl,hu⟩
  · linarith only [hs, hz, omitted_axis hD hp hd hv, hu]

/-- The score test is necessary and sufficient for the open observation
window. Here Z is the observed maximum B(p)/p. -/
theorem window_iff (hA : 0 < A) (hb : b ≤ 25) (hD : 756 ≤ D)
    (hx : 36 * (A : ℝ) ≤ b * D) (hp : (D+1)^4 ≤ p)
    (data : MaximumData P A b D p Z) :
    |Z - target A b| < 1/(5*D^2) ↔ Wins P A b := by
  have hD₀ : 0 < D := by linarith
  have hpos : 0 < 1/(5*D^2) := by positivity
  rw [abs_lt]
  constructor
  · rintro ⟨hl,hu⟩
    obtain ⟨d,m,hr,hc,hs,_⟩ := maximizing_profile hA hb hD hx hp data
      (by linarith only [hl])
    have hall : ∀ i j, P i j → score i j ≤ target A b := by
      intro i j hij
      by_contra! hgt
      obtain ⟨hi,hiD⟩ := data.range i j hij
      have gap := score_gap hA hb hx hi hiD hgt.ne'
      rw [abs_of_pos (sub_pos.mpr hgt)] at gap
      have hg : 1/(5*D^2) < 6/(25*D^2) := by
        field_simp
        norm_num
      linarith only [hu, hg, gap, data.lower i j hij]
    exact ⟨⟨d,m,hr,hc,le_antisymm (hall d m hr) hs⟩,fun i j hij _ => hall i j hij⟩
  · rintro ⟨⟨d,m,hr,_,he⟩,hall⟩
    have hlo := data.lower d m hr
    rw [he] at hlo
    obtain ⟨i,j,hij,hc,_,hu⟩ := maximizing_profile hA hb hD hx hp data
      (by linarith only [hlo,hpos])
    have hg : 1/(32*D^2) < 1/(5*D^2) := by
      field_simp
      norm_num
    exact ⟨by linarith only [hlo,hpos],by linarith only [hu,hg,hall i j hij hc]⟩

end GrossCrossings.Directional.AtomWindow
