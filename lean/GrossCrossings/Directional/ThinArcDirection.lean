import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Coding orthogonal pairs by one direction and two contents

The form is nonsingular and symmetric. No positivity, primitivity or
restriction on its discriminant is needed here.
-/

namespace GrossCrossings.Directional.ThinArc

abbrev Vec := ℤ × ℤ

def content (x : Vec) : ℕ := x.1.gcd x.2

def perp (a b c : ℤ) (x y : Vec) : Prop :=
  (a*x.1 + b*x.2)*y.1 + (b*x.1 + c*x.2)*y.2 = 0

def form (a b c : ℤ) (x : Vec) : ℤ := a*x.1^2 + 2*b*x.1*x.2 + c*x.2^2

theorem perp_symm {a b c : ℤ} {x y : Vec} (h : perp a b c x y) : perp a b c y x := by
  unfold perp at *
  linear_combination h

theorem perp_of_equal {a b c : ℤ} {v w : Vec} (he : form a b c v = form a b c w) :
    perp a b c (v-w) (v+w) := by
  simp only [perp, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
  unfold form at he
  linear_combination he

theorem content_zero {x : Vec} : content x = 0 ↔ x = 0 := by
  rw [content, Int.gcd_eq_zero_iff]
  rw [Prod.ext_iff]
  rfl

/-- Orthogonality to one nonzero vector forces a common rational line. -/
theorem parallel {a b c : ℤ} (hd : a*c-b*b ≠ 0) {x y z : Vec}
    (hx : x ≠ 0) (hy : perp a b c x y) (hz : perp a b c x z) :
    y.1*z.2 = y.2*z.1 := by
  by_contra hn
  have hn' : y.1*z.2-y.2*z.1 ≠ 0 := sub_ne_zero.mpr hn
  unfold perp at hy hz
  have hr : a*x.1 + b*x.2 = 0 := by
    apply mul_right_cancel₀ hn'
    linear_combination z.2 * hy - y.2 * hz
  have hs : b*x.1 + c*x.2 = 0 := by
    apply mul_right_cancel₀ hn'
    linear_combination y.1 * hz - z.1 * hy
  apply hx
  refine Prod.ext ?_ ?_
  · change x.1 = 0
    apply mul_left_cancel₀ hd
    linear_combination c * hr - b * hs
  · change x.2 = 0
    apply mul_left_cancel₀ hd
    linear_combination a * hs - b * hr

private theorem multiple {x y : Vec} (hx : x ≠ 0)
    (hg : content x = content y) (hp : x.1*y.2 = x.2*y.1) :
    ∃ k : ℤ, y.1 = k*x.1 ∧ y.2 = k*x.2 := by
  let p := x.1.gcdA x.2
  let q := x.1.gcdB x.2
  have hgz : (content x : ℤ) ≠ 0 := by exact_mod_cast mt content_zero.mp hx
  have hb : (content x : ℤ) = x.1*p + x.2*q := Int.gcd_eq_gcd_ab _ _
  have hk : (content x : ℤ) ∣ y.1*p + y.2*q := by
    rw [hg]
    obtain ⟨r,hr⟩ := Int.gcd_dvd_left y.1 y.2
    obtain ⟨s,hs⟩ := Int.gcd_dvd_right y.1 y.2
    refine ⟨r*p+s*q, ?_⟩
    change y.1*p+y.2*q = (y.1.gcd y.2 : ℤ) * (r*p+s*q)
    linear_combination p*hr+q*hs
  obtain ⟨k,hk⟩ := hk
  refine ⟨k, ?_, ?_⟩
  · apply mul_left_cancel₀ hgz
    rw [← mul_assoc _ k, ← hk, hb]
    linear_combination -q * hp
  · apply mul_left_cancel₀ hgz
    rw [← mul_assoc _ k, ← hk, hb]
    linear_combination p * hp

/-- Two vectors on one rational line with the same content and signs agree.
Zero coordinates need no exception in the sign function. -/
theorem eq_of_parallel {x y : Vec}
    (hg : content x = content y) (hp : x.1*y.2 = x.2*y.1)
    (hs : 0 ≤ x.1 ↔ 0 ≤ y.1) (ht : 0 ≤ x.2 ↔ 0 ≤ y.2) : x = y := by
  by_cases hx : x = 0
  · exact hx.trans (content_zero.mp (hg.symm.trans (content_zero.mpr hx))).symm
  have hy : y ≠ 0 := by
    intro hy
    exact hx (content_zero.mp (hg.trans (content_zero.mpr hy)))
  obtain ⟨k,hk,hk'⟩ := multiple hx hg hp
  obtain ⟨l,hl,hl'⟩ := multiple hy hg.symm (by linear_combination -hp)
  have he : l*k = 1 := by
    by_cases h : x.1 = 0
    · have h' : x.2 ≠ 0 := fun hh => hx (Prod.ext h hh)
      apply mul_right_cancel₀ h'
      rw [mul_assoc, ← hk', ← hl', one_mul]
    · apply mul_right_cancel₀ h
      rw [mul_assoc, ← hk, ← hl, one_mul]
  have hu : IsUnit k := ⟨⟨k,l,(mul_comm _ _).trans he,he⟩,rfl⟩
  rcases Int.isUnit_iff.mp hu with h|h
  · exact Prod.ext (by simpa [h] using hk.symm) (by simpa [h] using hk'.symm)
  · simp only [h, neg_one_mul] at hk hk'
    exact Prod.ext (by omega) (by omega)

def direction (x : Vec) : Vec :=
  (x.1 / (content x : ℤ), x.2 / (content x : ℤ))

def height (x : Vec) : ℕ := max x.1.natAbs x.2.natAbs

theorem recover (x : Vec) :
    x.1 = (content x : ℤ)*(direction x).1 ∧ x.2 = (content x : ℤ)*(direction x).2 :=
  ⟨(Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)).symm,
   (Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)).symm⟩

theorem content_le (x : Vec) : content x ≤ height x := by
  by_cases hx : x.1.natAbs = 0
  · simp [height,content,Int.gcd_def,hx]
  exact le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hx)
    (show content x ∣ x.1.natAbs from Nat.gcd_dvd_left _ _)) (le_max_left _ _)

theorem height_eq (x : Vec) : height x = content x * height (direction x) := by
  have h1 := congrArg Int.natAbs (recover x).1
  have h2 := congrArg Int.natAbs (recover x).2
  rw [Int.natAbs_mul, Int.natAbs_natCast] at h1 h2
  rw [height, height, h1, h2, Nat.mul_max_mul_left]

/-- Translation of the content-height duality into a dyadic box, including
the zero vector in band zero. -/
theorem direction_le {V j : ℕ} {x : Vec} (hv : height x ≤ V)
    (hj : Nat.log 2 (content x) = j) : height (direction x) ≤ V / 2^j := by
  by_cases hx : content x = 0
  · rw [content_zero.mp hx]
    simp [height, direction]
  rw [← hj, Nat.le_div_iff_mul_le (by positivity), mul_comm]
  refine le_trans (Nat.mul_le_mul_right _ (Nat.pow_log_le_self _ hx)) ?_
  rwa [← height_eq]

end GrossCrossings.Directional.ThinArc
