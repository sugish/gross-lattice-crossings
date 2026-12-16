import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# No plane collision at the cubic scale

An exact signed separation holds on *all* integral shells of Y.
No primitivity, primality or congruence restriction is needed here.
The identification of the first exterior norm in X and the exclusion
of nonzero heights in Y are separate geometric statements.
-/

namespace GrossCrossings.Directional.DelayCubicCollision
noncomputable section

variable {r t D d L k a b : ℤ}

def shell (a b : ℤ) := a^2 + a*b + b^2

def QY (d m D a b : ℤ) := d * shell a b - 2*m*a*b - D*b^2

/-- The numerator of the gap from kd to the proposed exterior norm L. -/
def gap (r t D : ℤ) : ℤ :=
  10*r^3 + (16*D-22*t-13)*r^2 + (2+6*t)*r - 4*D + 10*t + 7

def mainTerm (r t D : ℤ) : ℤ :=
  2*r^3 - (30*t+13)*r^2 + (2+6*t)*r - 4*D + 10*t + 7

theorem shell_bounds (hs : a^2+a*b+b^2=k) :
    3*a*b ≤ k ∧ 3*b^2 ≤ 4*k ∧ -(a*b) ≤ k := by
  constructor
  · linarith only [hs,sq_nonneg (a-b)]
  constructor
  · linarith only [hs,sq_nonneg (2*a+b)]
  linarith only [hs,sq_nonneg (a+b)]

/-- The two discarded squares in the lower bound, together with the
signed linear term measuring the distance from the central shell. -/
theorem all_shell_identity (a b : ℤ) (hL : 12*(r^2*d-L) = gap r t D) :
    12*(QY d (r+t) D a b-L) =
      mainTerm r t D + 8*(r+t)*(a-b)^2 + 4*D*(2*a+b)^2 +
        (12*d-8*(r+t)-16*D)*(shell a b-r^2) := by
  unfold QY shell mainTerm
  unfold gap at hL
  linear_combination hL

theorem central_identity (hs : shell a b = r^2) (hL : 12*(r^2*d-L) = gap r t D) :
    12*(QY d (r+t) D a b-L) =
      mainTerm r t D + 8*(r+t)*(a-b)^2 + 4*D*(2*a+b)^2 := by
  rw [all_shell_identity a b hL,hs,sub_self,mul_zero,add_zero]

private theorem powers (hr : 24 ≤ r) :
    24*r ≤ r^2 ∧ 24*r^2 ≤ r^3 ∧ 24*r^3 ≤ r^4 := by
  have h : 0 ≤ r := by omega
  refine ⟨?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right hr h]
  · linarith only [mul_le_mul_of_nonneg_right hr (sq_nonneg r)]
  linarith only [mul_le_mul_of_nonneg_right hr (show 0 ≤ r^3 by positivity)]

/-- A concrete threshold uniform over both signs and all 0 ≤ D ≤ r². -/
theorem main_pos (hr : 24 ≤ r) (ht : |t| ≤ 1) (hu : D ≤ r^2) :
    0 < mainTerm r t D := by
  obtain ⟨ht₀,ht₁⟩ := abs_le.mp ht
  obtain ⟨h₂,h₃,_⟩ := powers hr
  have h : 0 ≤ r := by omega
  unfold mainTerm
  linarith only [hr,hu,h₂,h₃,ht₀,mul_le_mul_of_nonneg_right ht₁ (sq_nonneg r),
    mul_le_mul_of_nonneg_right ht₀ h]

private theorem small_gap (hr : 24 ≤ r) (ht : |t| ≤ 1)
    (hl : 0 ≤ D) (hu : D ≤ r^2) (hd : 4*r^4 ≤ d) (hL : 12*(r^2*d-L) = gap r t D) :
    (d+2*(r+t))*(r^2-1) < L := by
  obtain ⟨ht₀,ht₁⟩ := abs_le.mp ht
  obtain ⟨h₂,h₃,h₄⟩ := powers hr
  have h : 0 ≤ r := by omega
  unfold gap at hL
  linarith only [hr,hd,hL,h₂,h₃,h₄,hl,ht₀,
    mul_le_mul_of_nonneg_right ht₁ (sq_nonneg r),
    mul_le_mul_of_nonneg_right ht₁ h,mul_le_mul_of_nonneg_right hu (sq_nonneg r)]

/-- Strict separation, with the sign on every integral shell specified.
The only lower bound used on d is 4r⁴. -/
theorem all_shells (hr : 24 ≤ r) (ht : |t| ≤ 1) (hl : 0 ≤ D) (hu : D ≤ r^2)
    (hd : 4*r^4 ≤ d) (hL : 12*(r^2*d-L) = gap r t D) (a b : ℤ) :
    (shell a b < r^2 → QY d (r+t) D a b < L) ∧
    (r^2 ≤ shell a b → L < QY d (r+t) D a b) := by
  have hmt : 0 ≤ r+t := by have := (abs_le.mp ht).1; omega
  obtain ⟨h₂,h₃,h₄⟩ := powers hr
  constructor
  · intro hs
    have hb := (shell_bounds (a:=a) (b:=b) (k:=shell a b) rfl).2.2
    have h₀ : 0 ≤ d+2*(r+t) := by linarith only [hd,hmt,sq_nonneg (r^2)]
    apply lt_of_le_of_lt _ (small_gap hr ht hl hu hd hL)
    calc
      QY d (r+t) D a b ≤ (d+2*(r+t))*shell a b := by
        unfold QY
        linarith only [mul_le_mul_of_nonneg_left hb hmt,mul_nonneg hl (sq_nonneg b)]
      _ ≤ (d+2*(r+t))*(r^2-1) := mul_le_mul_of_nonneg_left (by omega) h₀
  intro hs
  have hcoeff : 0 ≤ 12*d-8*(r+t)-16*D := by
    linarith only [hr,h₂,h₃,h₄,hd,hu,(abs_le.mp ht).2]
  have hpos : 0 < 12*(QY d (r+t) D a b-L) := by
    rw [all_shell_identity a b hL]
    have := main_pos hr ht hu
    have := sub_nonneg.mpr hs
    positivity
  linarith only [hpos]

theorem no_collision (hr : 24 ≤ r) (ht : |t| ≤ 1) (hl : 0 ≤ D) (hu : D ≤ r^2)
    (hd : 3*d = 13*r^4+2*r^2-3) (hL : 12*(r^2*d-L) = gap r t D)
    (a b : ℤ) : QY d (r+t) D a b ≠ L := by
  have hs : 4*r^4 ≤ d := by
    linarith only [hr,hd,(powers hr).1,sq_nonneg (r^2)]
  obtain ⟨h₁,h₂⟩ := all_shells hr ht hl hu hs hL a b
  exact (lt_or_ge (shell a b) (r^2)).elim (fun h => (h₁ h).ne) (fun h => (h₂ h).ne')

end
end GrossCrossings.Directional.DelayCubicCollision
