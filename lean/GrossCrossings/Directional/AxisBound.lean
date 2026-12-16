import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Numerical bounds along a shortest Gross axis. The lattice arguments supplying
the reduced block, the transfer alternatives and the allowed values of d are
separate inputs. All inequalities are in integers, with denominators cleared.
-/

namespace GrossCrossings.Directional

/-- Square completion for the adjugate of [[2k,W,v],[W,2b,u],[v,u,2c]].
The shortest axis is the last coordinate. -/
theorem axis_completion {p d k b W v u c : ℤ}
    (hd : d = 4*k*b-W^2) (hp : d*c = p+k*u^2-W*u*v+b*v^2) (x y z : ℤ) :
    d * ((4*b*c-u^2)*x^2 + 2*(u*v-2*W*c)*x*y + (4*k*c-v^2)*y^2 +
         2*((W*u-2*b*v)*x+(W*v-2*k*u)*y)*z + d*z^2) =
      4*p*(b*x^2-W*x*y+k*y^2) +
        (d*z+(W*u-2*b*v)*x+(W*v-2*k*u)*y)^2 := by
  rw [show p = d*c-k*u^2+W*u*v-b*v^2 by linarith only [hp], hd]
  ring

/-- Each projected basis vector can be centered independently along the axis. -/
theorem axis_center {d : ℤ} (hd : 0 < d) (a : ℤ) :
    ∃ z : ℤ, -d ≤ 2*(d*z+a) ∧ 2*(d*z+a) ≤ d := by
  have h₀ := Int.emod_nonneg a (show d ≠ 0 by omega)
  have h₁ := Int.emod_lt_of_pos a hd
  have he := Int.emod_add_mul_ediv a d
  by_cases h : 2*(a%d) ≤ d
  · refine ⟨-(a/d), ?_⟩
    rw [mul_neg]
    omega
  · refine ⟨-(a/d)-1, ?_⟩
    rw [mul_sub, mul_neg, mul_one]
    omega

/-- Data from a reduced binary block and two centered lifts.
The lift of the projected minimum k has norm g and absolute pairing t.
The other lift has norm l and signed pairing u. -/
structure AxisData (p d k b W g l t u : ℤ) : Prop where
  prime_pos : 0 < p
  long : 300 ≤ d
  pos : 0 < k
  red : k ≤ b
  cross : W^2 ≤ k^2
  det : d = 4*k*b-W^2
  first : d*g = 4*p*k+t^2
  second : d*l = 4*p*b+u^2
  t_nonneg : 0 ≤ t
  t_le : 2*t ≤ d
  u_le : 4*u^2 ≤ d^2

variable {p d k b W g l t u D c h : ℤ}

theorem AxisData.reduced (a : AxisData p d k b W g l t u) : 3*k^2 ≤ d := by
  linarith only [a.det, a.cross, mul_le_mul_of_nonneg_left a.red a.pos.le]

/-- The continuous bound 4b/d ≤ 1/k+k/d is at most 349/2100.
For k = 7 this uses 1/7+7/300 = 349/2100. -/
theorem AxisData.strict_block (a : AxisData p d k b W g l t u) (hk : 7 ≤ k) :
    8400*b ≤ 349*d := by
  have haux : 2100*k^2 ≤ (349*k-2100)*d := by
    by_cases he : k = 7
    · subst k
      linarith only [a.long]
    by_cases he' : k = 8
    · subst k
      linarith only [a.long]
    · have h₁ : 700 ≤ 349*k-2100 := by omega
      have h₂ : 0 ≤ d := by linarith only [a.long]
      linarith only [a.reduced, mul_le_mul_of_nonneg_right h₁ h₂]
  apply le_of_mul_le_mul_left _ a.pos
  linarith only [a.det, a.cross, haux]

theorem AxisData.large (a : AxisData p d k b W g l t u) (hk : 7 ≤ k) :
    24*b ≤ d := by
  linarith only [a.strict_block hk, a.long]

theorem AxisData.centered (a : AxisData p d k b W g l t u) :
    4*t^2 ≤ d^2 := by
  linarith only [mul_nonneg (sub_nonneg.mpr a.t_le)
    (show 0 ≤ d+2*t by linarith only [a.long, a.t_nonneg])]

theorem AxisData.first_bound (a : AxisData p d k b W g l t u) :
    12*g ≤ 2*p+3*d := by
  have hd : 0 < d := by linarith only [a.long]
  have hk : 24*k ≤ d := by
    by_cases h₁ : k ≤ 7
    · linarith only [a.long, h₁]
    · have h₂ : 0 ≤ k-8 := by omega
      linarith only [a.reduced, mul_nonneg a.pos.le h₂]
  apply le_of_mul_le_mul_left _ hd
  linarith only [a.first, a.centered, mul_le_mul_of_nonneg_left hk a.prime_pos.le]

/-- For a nonsaturated matched plane of index two in the other lattice,
the primitive difference vector here has norm d+g−2t. -/
theorem AxisData.half_bound (a : AxisData p d k b W g l t u) (hk : k = 4) :
    d*(d+g-2*t) = 16*p+(d-t)^2 ∧ 6*(g-2*t) ≤ p := by
  subst k
  have hd : 0 < d := by linarith only [a.long]
  constructor
  · linarith only [a.first]
  · apply le_of_mul_le_mul_left _ hd
    have ht : 0 ≤ 2*d-t := by linarith only [hd, a.t_le]
    linarith only [a.first, mul_nonneg a.t_nonneg ht,
      mul_le_mul_of_nonneg_left (show 96 ≤ d by linarith only [a.long]) a.prime_pos.le]

/-- Equivalent to l ≤ (1+c/D)p/6 + d/4. Only k=6 needs a bound on W. -/
theorem AxisData.third_bound (a : AxisData p d k b W g l t u)
    (hD : 0 < D) (hc : 0 ≤ c) (h₆ : k = 6 → D*W^2 ≤ c*d) (hk : 6 ≤ k) :
    12*D*l ≤ 2*(D+c)*p+3*D*d := by
  have hd : 0 < d := by linarith only [a.long]
  have hb : 24*D*b ≤ (D+c)*d := by
    by_cases he : k = 6
    · subst k
      linarith only [h₆ rfl, congrArg (fun n : ℤ => D*n) a.det]
    · linarith only [mul_le_mul_of_nonneg_left (a.large (by omega)) hD.le,
        mul_nonneg hc hd.le]
  apply le_of_mul_le_mul_left _ hd
  linarith only [congrArg (fun n : ℤ => D*n) a.second,
    mul_le_mul_of_nonneg_left hb a.prime_pos.le, mul_le_mul_of_nonneg_left a.u_le hD.le]

/-- Geometric alternatives for the first excess h. The third case is
the half-sum obstruction. The last case uses a completing basis vector. -/
def AxisWitness (h d k g l t : ℤ) : Prop :=
  h ≤ d ∨ h ≤ g ∨ (k = 4 ∧ h ≤ d+g-2*t) ∨ (6 ≤ k ∧ h ≤ l)

theorem axis_bound (a : AxisData p d k b W g l t u)
    (hD : 0 < D) (hc : 0 ≤ c) (h₆ : k = 6 → D*W^2 ≤ c*d)
    (w : AxisWitness h d k g l t) :
    6*D*(h-d) ≤ (D+c)*p := by
  have hd : 0 < d := by linarith only [a.long]
  have small : 6*(h-d) ≤ p → 6*D*(h-d) ≤ (D+c)*p := by
    intro hw
    linarith only [mul_le_mul_of_nonneg_left hw hD.le, mul_nonneg hc a.prime_pos.le]
  rcases w with h₁ | h₂ | ⟨hk, h₃⟩ | ⟨hk, h₄⟩
  · apply small
    linarith only [h₁, a.prime_pos]
  · apply small
    linarith only [h₂, a.first_bound, hd]
  · apply small
    linarith only [h₃, (a.half_bound hk).2]
  · linarith only [a.third_bound hD hc h₆ hk, mul_le_mul_of_nonneg_left h₄ hD.le,
      mul_nonneg hD.le hd.le]

/-- Lower-limit application: no exceptional discriminant class is needed. -/
theorem axis_bound_36 (a : AxisData p d k b W g l t u)
    (hD : 0 < D) (hm : D ≤ d) (w : AxisWitness h d k g l t) :
    6*D*(h-d) ≤ (D+36)*p := by
  refine axis_bound a hD (by decide) ?_ w
  rintro rfl
  linarith only [mul_le_mul_of_nonneg_left a.cross hD.le, hm]

/-- Accumulation-point application: d=D forces W²=1 or 25 for k=6.
For d ≥ 2D the crude bound W² ≤ 36 is enough. -/
theorem axis_bound_25 (a : AxisData p d k b W g l t u)
    (hD : 0 < D) (hmod : D % 24 = 23) (hm : d = D ∨ 2*D ≤ d)
    (w : AxisWitness h d k g l t) :
    6*D*(h-d) ≤ (D+25)*p := by
  refine axis_bound a hD (by decide) ?_ w
  rintro rfl
  rcases hm with rfl | hlarge
  · have he : d = 24*b-W^2 := by linarith only [a.det]
    have hw : W^2 ≤ 36 := by linarith only [a.cross]
    have h₁ : W^2 ≤ 25 := by omega
    linarith only [mul_le_mul_of_nonneg_left h₁ hD.le]
  · linarith only [mul_le_mul_of_nonneg_left a.cross hD.le, hlarge, hD]

/-- The shortest-axis assumption forces d = O(p^(2/3)), with no roots
or real arithmetic needed in the statement. -/
theorem AxisData.volume (a : AxisData p d k b W g l t u) (hg : d ≤ g) :
    27*d^3 ≤ 256*p^2 := by
  have hd : 0 < d := by linarith only [a.long]
  have hs : 3*d^2 ≤ 16*p*k := by
    linarith only [a.first, a.centered, mul_le_mul_of_nonneg_left hg hd.le]
  have h₀ : 0 ≤ 3*d^2 := by linarith only [sq_nonneg d]
  apply le_of_mul_le_mul_left _ hd
  linarith only [mul_le_mul hs hs h₀ (h₀.trans hs),
    mul_le_mul_of_nonneg_left a.reduced (sq_nonneg p)]

/-- All norms to be transferred are below p. -/
theorem AxisData.below (a : AxisData p d k b W g l t u) (hg : d ≤ g) :
    5*d < p ∧ g < p ∧ (k = 4 → d+g-2*t < p) ∧ (6 ≤ k → l < p) := by
  have hd : 0 < d := by linarith only [a.long]
  have hs : 5*d < p := by
    by_contra! hf
    linarith only [a.volume hg, mul_le_mul hf hf a.prime_pos.le (a.prime_pos.le.trans hf),
      mul_le_mul_of_nonneg_right a.long (sq_nonneg d), mul_pos hd hd]
  refine ⟨hs, ?_, ?_, ?_⟩
  · linarith only [hs, a.prime_pos, a.first_bound]
  · intro hk
    linarith only [hs, a.prime_pos, (a.half_bound hk).2]
  · intro hk
    have h₆ : k = 6 → 1*W^2 ≤ 1*d := by
      rintro rfl
      linarith only [a.cross, a.long]
    linarith only [hs, a.prime_pos, a.third_bound (by decide : (0:ℤ) < 1)
      (by decide : (0:ℤ) ≤ 1) h₆ hk]

private theorem axis_centered_gap {j m v : ℤ} (hp : 0 < p) (hd : 0 < d)
    (hm : d*m = 4*p*j+v^2) (hv : 4*v^2 ≤ d^2) (hj : 8400*j ≤ 349*d) :
    2100*(m-d) ≤ 349*p := by
  apply le_of_mul_le_mul_left _ hd
  linarith only [hm, hv, sq_nonneg d, mul_le_mul_of_nonneg_left hj hp.le]

/-- The completing vector at indices ≥ 7 has a uniform gap below p/6
after subtracting d. -/
theorem AxisData.third_gap (a : AxisData p d k b W g l t u) (hk : 7 ≤ k) :
    2100*(l-d) ≤ 349*p := by
  exact axis_centered_gap a.prime_pos (by linarith only [a.long])
    a.second a.u_le (a.strict_block hk)

/-- Every nonexceptional alternative has the same gap. -/
theorem axis_gap (a : AxisData p d k b W g l t u) (hk : k ≠ 6)
    (w : AxisWitness h d k g l t) :
    2100*(h-d) ≤ 349*p := by
  have hd : 0 < d := by linarith only [a.long]
  rcases w with h₁ | h₂ | ⟨he, h₃⟩ | ⟨he, h₄⟩
  · linarith only [h₁, a.prime_pos]
  · have hk' : 8400*k ≤ 349*d := by
      by_cases he : 7 ≤ k
      · linarith only [a.strict_block he, a.red]
      · linarith only [he, a.long]
    linarith only [h₂, axis_centered_gap a.prime_pos hd a.first a.centered hk']
  · subst k
    have ht : 0 ≤ 2*d-t := by linarith only [hd, a.t_le]
    apply le_of_mul_le_mul_left _ hd
    linarith only [a.first, mul_nonneg a.t_nonneg ht, mul_le_mul_of_nonneg_left h₃ hd.le,
      mul_le_mul_of_nonneg_left a.long a.prime_pos.le, a.prime_pos]
  · linarith only [h₄, a.third_gap (by omega)]

theorem axis_bound_gap (a : AxisData p d k b W g l t u) (hk : k ≠ 6)
    (w : AxisWitness h d k g l t) :
    6*1000*(h-d) ≤ 999*p := by
  linarith only [axis_gap a hk w, a.prime_pos]

/-- For a fixed sieve parameter D, the shortest-axis error can be absorbed
once p reaches 10D³. -/
theorem AxisData.dilution (a : AxisData p d k b W g l t u) (hg : d ≤ g)
    (hD : 0 < D) (hp : 10*D^3 ≤ p) : D*d ≤ p := by
  by_contra! hb
  have hp₀ := a.prime_pos
  have hd₀ := hp₀.le.trans hb.le
  have h₂ := mul_le_mul hb.le hb.le hp₀.le hd₀
  have h₃ := mul_le_mul h₂ hb.le hp₀.le (mul_nonneg hd₀ hd₀)
  linarith only [h₃, mul_le_mul_of_nonneg_left (a.volume hg) (pow_nonneg hD.le 3),
    mul_le_mul_of_nonneg_right hp (sq_nonneg p), mul_pos (mul_pos hp₀ hp₀) hp₀]

end GrossCrossings.Directional
