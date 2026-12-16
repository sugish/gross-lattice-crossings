import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A reduced rational approximation to the modular inverse

This is the arithmetic in the close-frequency comparison. All
frequencies and representatives, including m, may be signed.
The denominator is always the positive reduced denominator.
-/

namespace GrossCrossings.Directional.DelayInverse
noncomputable section

/-- The lift of the difference of rational frequencies. The integer k
can be any choice of representative, in particular a nearest integer. -/
theorem frequency_lift {f g ℓ a b s k m u : ℤ}
    (hm : m = a*g*ℓ - b*f*ℓ + s*f*g - k*f*g*ℓ)
    (hu : f ∣ a*u - 1) :
    ∃ v : ℤ, m*u = g*ℓ + v*f := by
  obtain ⟨w,hw⟩ := hu
  refine ⟨g*ℓ*w - b*ℓ*u + s*g*u - k*g*ℓ*u, ?_⟩
  rw [hm]
  linear_combination g*ℓ*hw

/-- Undo the two small divisors i and j of the original moduli. -/
theorem inverse_identity {f g ℓ m u v : ℤ} (i j : ℤ)
    (h : m*u = g*ℓ + v*f) :
    j*m*u = (j*v+i*ℓ)*f + ℓ*(j*g-i*f) := by
  linear_combination j*h

variable {j m n E u f : ℤ}

/-- For a signed numerator and denominator, every cancelled divisor
divides the residual integer E and also |j| gcd(m,E). -/
theorem cancelled_dvd (h : j*m*u = n*f + E) :
    (Int.gcd (j*m) n : ℤ) ∣ E ∧
    Int.gcd (j*m) n ∣ j.natAbs * Int.gcd m E := by
  have he : (Int.gcd (j*m) n : ℤ) ∣ E := by
    rw [show E = j*m*u - n*f by omega]
    exact dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _)
      (dvd_mul_of_dvd_left (Int.gcd_dvd_right _ _) _)
  refine ⟨he, ?_⟩
  rw [Int.gcd_eq_natAbs_gcd_natAbs m E, ← Nat.gcd_mul_left, ← Int.natAbs_mul]
  apply Nat.dvd_gcd
  · exact Nat.gcd_dvd_left _ _
  have hh := Int.natAbs_dvd_natAbs.mpr he
  rw [Int.natAbs_natCast] at hh
  exact hh.trans (dvd_mul_left _ _)

/-- The exact denominator after reduction, even when jm is negative.
The lower bound comes with the stronger divisibility |m| ∣ q gcd(m,E). -/
theorem denominator (h : j*m*u = n*f + E) (hj : j ≠ 0) (hm : m ≠ 0) :
    let a := Rat.divInt n (j*m)
    0 < a.den ∧ a.num.natAbs.Coprime a.den ∧
    a.den * Int.gcd (j*m) n = j.natAbs * m.natAbs ∧
    m.natAbs ∣ a.den * Int.gcd m E ∧
    m.natAbs ≤ a.den * Int.gcd m E ∧ a.den ≤ j.natAbs * m.natAbs := by
  let a := Rat.divInt n (j*m)
  have hj' := Int.natAbs_pos.mpr hj
  have hm' := Int.natAbs_pos.mpr hm
  have he : a.den * Int.gcd (j*m) n = j.natAbs * m.natAbs := by
    unfold a
    rw [Rat.den_divInt,if_neg (mul_ne_zero hj hm),← Int.natAbs_mul,mul_comm]
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hd : m.natAbs ∣ a.den * Int.gcd m E := by
    apply Nat.dvd_of_mul_dvd_mul_left hj'
    rw [← he, mul_left_comm j.natAbs]
    exact mul_dvd_mul_left _ (cancelled_dvd h).2
  have hg : 0 < Int.gcd m E := Nat.gcd_pos_of_pos_left _ hm'
  exact ⟨a.den_pos,a.reduced,he,hd,Nat.le_of_dvd (Nat.mul_pos a.den_pos hg) hd,
    Nat.le_of_dvd (Nat.mul_pos hj' hm') ⟨_,he.symm⟩⟩

/-- The approximation error as an exact real expression. -/
theorem approximation (h : j*m*u = n*f + E) (hj : j ≠ 0) (hm : m ≠ 0) (hf : f ≠ 0) :
    let a := Rat.divInt n (j*m)
    (u:ℝ)/f = (a.num:ℝ)/a.den + (E:ℝ)/((j:ℝ)*m*f) := by
  let a := Rat.divInt n (j*m)
  have ha : (a.num:ℝ)/a.den = (n:ℝ)/((j:ℝ)*m) := by
    have ht := congrArg (fun x : ℚ => (x:ℝ)) a.num_div_den
    simp only [Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast] at ht
    rw [ht]
    exact (Rat.cast_divInt _ _).trans (by rw [Int.cast_mul])
  change (u:ℝ)/f = (a.num:ℝ)/a.den + _
  rw [ha]
  have hj' : (j:ℝ) ≠ 0 := by exact_mod_cast hj
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm
  have hf' : (f:ℝ) ≠ 0 := by exact_mod_cast hf
  have hh : (j:ℝ)*m*u = (n:ℝ)*f + E := by exact_mod_cast h
  field_simp
  linarith only [hh]

/-- A pointwise version of the two denominator bounds in the comparison.
The constants hidden in the scale of K enter through lo and hi. For
instance, K ≍ Uℓ/(ij), i,j ≤ R^8 and 1 ≤ ℓ ≤ R give the last two
hypotheses with lo and hi constant multiples of U. -/
theorem nonresonant (h : j*m*u = n*f + E) (hj : j ≠ 0) (hm : m ≠ 0)
    {R K lo hi : ℝ} (hr : 0 < R)
    (hg : (Int.gcd m E : ℝ) ≤ R^9)
    (hmin : K ≤ (m.natAbs:ℝ)*R^8) (hmax : (m.natAbs:ℝ) ≤ K*R)
    (hlo : lo ≤ K*R^16) (hhi : (j.natAbs:ℝ)*K ≤ hi*R) :
    let q := ((Rat.divInt n (j*m)).den : ℝ)
    (m.natAbs:ℝ) / R^9 ≤ q ∧ lo / R^33 ≤ q ∧ q ≤ hi * R^2 := by
  let q := ((Rat.divInt n (j*m)).den : ℝ)
  obtain ⟨_,_,_,_,hl,hu⟩ := denominator h hj hm
  have hq : 0 ≤ q := by unfold q; positivity
  have h₀ : (m.natAbs:ℝ) ≤ q * (Int.gcd m E : ℝ) := by unfold q; exact_mod_cast hl
  have h₁ : (m.natAbs:ℝ) ≤ q * R^9 := h₀.trans (mul_le_mul_of_nonneg_left hg hq)
  refine ⟨(div_le_iff₀ (by positivity)).mpr h₁,?_,?_⟩
  · apply (div_le_iff₀ (by positivity)).mpr
    calc
      lo ≤ K * R^16 := hlo
      _ ≤ (m.natAbs:ℝ)*R^8 * R^16 :=
        mul_le_mul_of_nonneg_right hmin (by positivity)
      _ ≤ q*R^9 * R^8 * R^16 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right h₁ (by positivity)
      _ = q * R^33 := by ring
  calc
    q ≤ (j.natAbs:ℝ)*m.natAbs := by unfold q; exact_mod_cast hu
    _ ≤ (j.natAbs:ℝ)*(K*R) := mul_le_mul_of_nonneg_left hmax (by positivity)
    _ = (j.natAbs:ℝ)*K * R := (mul_assoc _ _ _).symm
    _ ≤ hi*R*R := mul_le_mul_of_nonneg_right hhi hr.le
    _ = hi * R^2 := by ring

/-- Explicit small residual. If |E| ≤ C f and f,j are positive,
the normalized frequency error costs at most C/(j |m|). -/
theorem approximation_abs (h : j*m*u = n*f + E) (hj : 0 < j) (hm : m ≠ 0)
    (hf : 0 < f) {C : ℝ} (he : |(E:ℝ)| ≤ C * f) :
    let a := Rat.divInt n (j*m)
    |(u:ℝ)/f - (a.num:ℝ)/a.den| ≤ C/((j:ℝ)*|(m:ℝ)|) := by
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  have hf' : 0 < (f:ℝ) := by exact_mod_cast hf
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm
  dsimp only
  rw [approximation h hj.ne' hm hf.ne',add_sub_cancel_left,abs_div,abs_mul,abs_mul,
    abs_of_pos hj',abs_of_pos hf']
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ C*f*((j:ℝ)*|(m:ℝ)|) := mul_le_mul_of_nonneg_right he (by positivity)
    _ = _ := by ring

/-- The zero shift cannot pair distinct original moduli in a short
interval. This includes negative differences of the moduli. -/
theorem zero_shift {g ℓ v i : ℤ} (h : (0:ℤ)*u = g*ℓ + v*f)
    (hl : ℓ ≠ 0) (hnear : |ℓ*(j*g-i*f)| < f) : j*g = i*f := by
  have he := inverse_identity i j h
  have hd : f ∣ ℓ*(j*g-i*f) := by
    refine ⟨-(j*v+i*ℓ),?_⟩
    rw [mul_zero,zero_mul] at he
    linarith only [he]
  have hz : ℓ*(j*g-i*f) = 0 := by
    by_contra hne
    have hp : 0 < |ℓ*(j*g-i*f)| := abs_pos.mpr hne
    apply (not_le.mpr hnear)
    apply Int.le_of_dvd hp
    rcases le_total 0 (ℓ*(j*g-i*f)) with hh|hh
    · rwa [abs_of_nonneg hh]
    rwa [abs_of_nonpos hh,dvd_neg]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hl)

end
end GrossCrossings.Directional.DelayInverse
