import Mathlib.Algebra.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The discrete cubic and quartic corrections

The cubic coefficient depends on two integers of the same parity.
After minimizing it one still has both signs of t. The quartic
coefficient separates these signs, once the case (t,D) = (1,4)
has been excluded. These are exact comparisons of the coefficients.
The arithmetic exclusion follows from the determinant equation.
The asymptotic extraction of the coefficients is a separate step.
-/

namespace GrossCrossings.Directional.DelayCorrection
noncomputable section

def cubic (n t : ℤ) : ℝ :=
  max (n:ℝ) (13 * |(t:ℝ)| / 6 - (n:ℝ)/3)

def quartic (t D : ℤ) : ℝ :=
  -20/39 - 13/12 - 5*(t:ℝ)/6 + (D:ℝ)/3

variable {n t D : ℤ}

/-- Multiplying by six puts the whole optimization over the integers. -/
theorem cubic_scale (n t : ℤ) :
    6 * cubic n t = ((max (6*n) (13*|t| - 2*n) : ℤ) : ℝ) := by
  rw [cubic, mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 6)]
  push_cast
  ring_nf

/-- All values below three and the input pairs attaining them. -/
theorem cubic_cases (hn : 0 ≤ n) (hpar : n % 2 = t % 2) (hneq : n ≠ 0 ∨ t ≠ 0) :
    (n = 1 ∧ |t| = 1 ∧ cubic n t = 11/6) ∨
    (n = 2 ∧ t = 0 ∧ cubic n t = 2) ∨
    3 ≤ cubic n t := by
  by_cases h₁ : n = 1 ∧ |t| = 1
  · left
    refine ⟨h₁.1,h₁.2,?_⟩
    have h := cubic_scale n t
    rw [h₁.1,h₁.2] at h
    rw [h₁.1]
    norm_num at h
    linarith only [h]
  by_cases h₂ : n = 2 ∧ t = 0
  · right
    left
    refine ⟨h₂.1,h₂.2,?_⟩
    have h := cubic_scale n t
    rw [h₂.1,h₂.2] at h ⊢
    norm_num at h
    linarith only [h]
  right
  right
  have h : 18 ≤ max (6*n) (13*|t|-2*n) := by
    rcases le_total 0 t with ht|ht
    · rw [abs_of_nonneg ht] at h₁ ⊢
      omega
    rw [abs_of_nonpos ht] at h₁ ⊢
    omega
  have hs : 18 ≤ 6 * cubic n t := by
    rw [cubic_scale]
    exact_mod_cast h
  linarith only [hs]

/-- The least coefficient, both minimizers and the gap above them. -/
theorem cubic_minimum (hn : 0 ≤ n) (hpar : n % 2 = t % 2)
    (hneq : n ≠ 0 ∨ t ≠ 0) :
    11/6 ≤ cubic n t ∧
    (cubic n t ≤ 11/6 ↔ n = 1 ∧ |t| = 1) ∧
    (11/6 < cubic n t → 2 ≤ cubic n t) := by
  have h : n = 1 ∧ |t| = 1 → cubic n t = 11/6 := by
    rintro ⟨h₁,h₂⟩
    have hs := cubic_scale n t
    rw [h₁,h₂] at hs
    rw [h₁]
    norm_num at hs
    linarith only [hs]
  rcases cubic_cases hn hpar hneq with ⟨hn',ht,hc⟩ | ⟨_,_,hc⟩ | hc
  · exact ⟨hc.ge,⟨fun _ => ⟨hn',ht⟩,fun hi => (h hi).le⟩,
      fun hi => (hi.ne hc.symm).elim⟩
  · exact ⟨by linarith,⟨fun hi => by exfalso; linarith, fun hi => (h hi).le⟩,
      fun _ => hc.ge⟩
  exact ⟨by linarith,⟨fun hi => by exfalso; linarith, fun hi => (h hi).le⟩,
    fun _ => by linarith⟩

theorem quartic_scale (t D : ℤ) :
    156 * quartic t D = ((-249 - 130*t + 52*D : ℤ) : ℝ) := by
  unfold quartic
  push_cast
  ring

/-- The two smallest admissible coefficients and a further gap. -/
theorem quartic_cases (ht : |t| = 1) (hd : 0 < D) (h₄ : 4 ∣ D)
    (hex : ¬ (t = 1 ∧ D = 4)) :
    (t = 1 ∧ D = 8 ∧ quartic t D = 37/156) ∨
    (t = -1 ∧ D = 4 ∧ quartic t D = 89/156) ∨
    245/156 ≤ quartic t D := by
  by_cases h₁ : t = 1 ∧ D = 8
  · exact Or.inl ⟨h₁.1,h₁.2,by rw [h₁.1,h₁.2]; norm_num [quartic]⟩
  by_cases h₂ : t = -1 ∧ D = 4
  · exact Or.inr (Or.inl ⟨h₂.1,h₂.2,by rw [h₂.1,h₂.2]; norm_num [quartic]⟩)
  right
  right
  have h : 245 ≤ -249 - 130*t + 52*D := by
    rcases le_total 0 t with hp|hp
    · rw [abs_of_nonneg hp] at ht
      omega
    rw [abs_of_nonpos hp] at ht
    omega
  have hs : 245 ≤ 156 * quartic t D := by
    rw [quartic_scale]
    exact_mod_cast h
  linarith only [hs]

theorem quartic_minimum (ht : |t| = 1) (hd : 0 < D) (h₄ : 4 ∣ D)
    (hex : ¬ (t = 1 ∧ D = 4)) :
    37/156 ≤ quartic t D ∧
    (quartic t D < 89/156 ↔ t = 1 ∧ D = 8) ∧
    (quartic t D = 89/156 ↔ t = -1 ∧ D = 4) := by
  have h₁ : t = 1 ∧ D = 8 → quartic t D < 89/156 := by
    rintro ⟨rfl,rfl⟩
    norm_num [quartic]
  have h₂ : t = -1 ∧ D = 4 → quartic t D = 89/156 := by
    rintro ⟨rfl,rfl⟩
    norm_num [quartic]
  rcases quartic_cases ht hd h₄ hex with ⟨he,hv,hc⟩ | ⟨he,hv,hc⟩ | hc
  · exact ⟨by linarith,⟨fun _ => ⟨he,hv⟩,h₁⟩,⟨fun hi => by exfalso; linarith,h₂⟩⟩
  · exact ⟨by linarith,⟨fun hi => by exfalso; linarith,h₁⟩,⟨fun _ => ⟨he,hv⟩,h₂⟩⟩
  exact ⟨by linarith,⟨fun hi => by exfalso; linarith,h₁⟩,
    ⟨fun hi => by exfalso; linarith,h₂⟩⟩

/-- The polynomial equal to 48 times the prime parameter on the
surviving branch. -/
def primeNumerator (r : ℤ) : ℤ :=
  169*r^8 + 52*r^6 + 52*r^5 - 438*r^4 + 8*r^3 - 80*r^2 - 36*r + 81

variable {r p d m A : ℤ}

private theorem determinant_expansion (hd : 3*d = 13*r^4 + 2*r^2 - 3)
    (hdet : 16*p = 3*d^2 + 4*(m-D)*d - 4*m^2) :
    48*p = (13*r^4 + 2*r^2 - 3)^2 + 4*(m-D)*(13*r^4 + 2*r^2 - 3) - 12*m^2 := by
  rw [← hd]
  linarith only [hdet]

/-- On the excluded branch, r-1 divides 48 p. Primality of p
then forces r-1 to divide 48. The bound here concerns only this
arithmetic obstruction. -/
theorem exclude_four (hp : Prime p) (hr : 50 ≤ r) (hlt : r < p)
    (hd : 3*d = 13*r^4 + 2*r^2 - 3)
    (hdet : 16*p = 3*d^2 + 4*(m-D)*d - 4*m^2)
    (hm : m = r+t) : ¬ (t = 1 ∧ D = 4) := by
  rintro ⟨rfl,rfl⟩
  let Q := (r+1)*(13*r^2+15)*(13*r^4+2*r^2-3+4*r)-12*(r-1)
  have he : 48*p = (r-1)*Q := by
    rw [determinant_expansion hd hdet, hm]
    unfold Q
    ring
  have hdiv : p ∣ (r-1)*Q := he ▸ dvd_mul_left p 48
  rcases hp.dvd_or_dvd hdiv with h|⟨u,hu⟩
  · have := Int.le_of_dvd (by omega : 0 < r-1) h
    omega
  have h : r-1 ∣ 48 := by
    refine ⟨u, ?_⟩
    apply mul_right_cancel₀ hp.ne_zero
    rw [he,hu]
    ring
  have := Int.le_of_dvd (by decide : (0:ℤ) < 48) h
  omega

private theorem square_mod_four (hA : A^2 % 4 = D % 4)
    (he : 2 ∣ D) : 4 ∣ D := by
  rw [pow_two,Int.mul_emod] at hA
  rcases (show A%4 = 0 ∨ A%4 = 1 ∨ A%4 = 2 ∨ A%4 = 3 by omega)
    with h|h|h|h <;> rw [h] at hA <;> norm_num at hA <;> omega

/-- The determinant equation and the parity conditions in the two
minimizations force the degree-eight prime family below the second
quartic value. Neither primality of r nor prime-value conjectures
are needed for this implication. -/
theorem force_family (hp : Prime p) (hr : 50 ≤ r) (hlt : r < p)
    (hodd : r%2 = 1) (hd : 3*d = 13*r^4 + 2*r^2 - 3)
    (hdet : 16*p = 3*d^2 + 4*(m-D)*d - 4*m^2)
    (hD : 0 < D) (hm : 0 < m) (hev : 2 ∣ m)
    (hpar : D%2 = (m/2)%2) (hsq : A^2 % 4 = D % 4)
    (hn : 0 ≤ n) (hres : n%2 = (D-1)%2) (ht : m = n*r+t)
    (hc : cubic n t ≤ 11/6) :
    n = 1 ∧ |t| = 1 ∧ 4 ∣ D ∧ 4 ∣ m ∧ 37/156 ≤ quartic t D ∧
      (quartic t D < 89/156 ↔ t = 1 ∧ D = 8) ∧
      (quartic t D < 89/156 → m = r+1 ∧ r%4 = 3 ∧ 48*p = primeNumerator r) := by
  have hnt : n%2 = t%2 := by
    have ha := Int.mul_emod n r 2
    rw [hodd,mul_one] at ha
    omega
  have hne : n ≠ 0 ∨ t ≠ 0 := by
    by_contra! h
    rw [h.1, h.2, zero_mul,add_zero] at ht
    omega
  obtain ⟨hn₁,ht₁⟩ := (cubic_minimum hn hnt hne).2.1.mp hc
  rw [hn₁,one_mul] at ht
  have h₄ := square_mod_four hsq (by omega)
  obtain ⟨hlo,hbest,_⟩ :=
    quartic_minimum ht₁ hD h₄ (exclude_four hp hr hlt hd hdet ht)
  refine ⟨hn₁,ht₁,h₄,by omega,hlo,hbest,?_⟩
  intro h
  obtain ⟨ht',hD'⟩ := hbest.mp h
  refine ⟨by omega,by omega,?_⟩
  rw [determinant_expansion hd hdet, ht, ht', hD']
  unfold primeNumerator
  ring

/-- After clearing denominators, the rounded height in the surviving
family has the claimed cubic correction. -/
theorem rounded_identity {b : ℤ} (hd : 3*d = 13*r^4 + 2*r^2 - 3)
    (hb : 3*b = 4*r^2 - 1) :
    12*r*(r-6)*b - 6*(d-(r+1)*(r^2-1)) - 3*r*(r+1)^2 =
      -r*(10*r^3+93*r^2+8*r-15) := by
  linarith only [hd,congrArg (fun x : ℤ => r*(r-6)*x) hb]

/-- The plane obstruction comes strictly later than the rounded
off-plane height for r at least seven. -/
theorem rounded_gap {H : ℤ} (hr : 7 ≤ r)
    (hH : 12*H = 12*r^2*d - (10*r^3+93*r^2+8*r-15)) :
    H < r^2*(d-8) := by
  have h : 0 < (10*r-3)*r^2 :=
    mul_pos (by omega) (pow_pos (by omega) _)
  linarith only [h,hH,hr]

end
end GrossCrossings.Directional.DelayCorrection
