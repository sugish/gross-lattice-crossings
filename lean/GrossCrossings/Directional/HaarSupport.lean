import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The support endpoint in the three-dimensional Haar calculation

The argument uses the three projected squared lengths and the three
necessary constraints on the circular shifts. A quantitative determinant
inequality localizes the integration region directly, without compactness.
-/

namespace GrossCrossings.Directional.Haar

noncomputable section

def D (a b c : ℝ) := a*b-(a+b-c)^2/4

def height (w a : ℝ) := Real.sqrt (max (1-a/w) 0)

structure Feasible (w a b c : ℝ) : Prop where
  pos : 0 < w
  ab : a ≤ b
  bc : b ≤ c
  triangle : c ≤ a+b
  area : D a b c = 1
  cap : height w a ≤ 1/2
  total : height w a + height w b + height w c ≤ 1

variable {a b c x y z w : ℝ}

/-- The lower point has triangle margins at least m. Taking m = 0
gives monotonicity on the cone. -/
theorem D_gap {m : ℝ} (hx : x ≤ a) (hy : y ≤ b) (hz : z ≤ c)
    (ha : a ≤ b+c) (hb : b ≤ a+c) (hc : c ≤ a+b)
    (hx' : m ≤ y+z-x) (hy' : m ≤ x+z-y) (hz' : m ≤ x+y-z) :
    m*((a-x)+(b-y)+(c-z)) ≤ 4*(D a b c - D x y z) := by
  have h₁ : m ≤ b+c-a+(y+z-x) := by linarith
  have h₂ : m ≤ a+c-b+(x+z-y) := by linarith
  have h₃ : m ≤ a+b-c+(x+y-z) := by linarith
  unfold D
  linarith only [mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hx),
    mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hy),
    mul_le_mul_of_nonneg_right h₃ (sub_nonneg.mpr hz)]

theorem D_identity (hs : x+y+z = 1) :
    4*D (1-x^2) (1-y^2) (1-z^2) =
      3-2*(x^2+y^2+z^2)+(1-2*x)*(1-2*y)*(1-2*z) := by
  rw [show z = 1-x-y by linarith, D]
  ring

private theorem enlarge (hx : x ≤ 1/2) (hy : y ≤ 1/2) (hz : z ≤ 1/2)
    (hs : x+y+z ≤ 1) :
    ∃ i j k : ℝ, (x ≤ i ∧ i ≤ 1/2) ∧ (y ≤ j ∧ j ≤ 1/2) ∧
      (z ≤ k ∧ k ≤ 1/2) ∧ i+j+k = 1 := by
  let t := 1-(x+y+z)
  have ht : 0 ≤ t := sub_nonneg.mpr hs
  have h₀ : 0 < 1+2*t := by linarith
  have f (a : ℝ) (ha : a ≤ 1/2) : a ≤ (a+t)/(1+2*t) ∧ (a+t)/(1+2*t) ≤ 1/2 := by
    rw [le_div_iff₀ h₀, div_le_iff₀ h₀]
    constructor <;> linarith only [ha,mul_le_mul_of_nonneg_right ha ht]
  refine ⟨_,_,_,f x hx,f y hy,f z hz,?_⟩
  rw [← add_div, ← add_div, div_eq_iff h₀.ne']
  unfold t
  ring

private theorem height_le (hw : 0 < w) (hab : a ≤ b) : height w b ≤ height w a :=
  Real.sqrt_le_sqrt (max_le_max (sub_le_sub_left (div_le_div_of_nonneg_right hab hw.le) _) le_rfl)

private theorem bounds (hw : 0 < w) (h : height w a ≤ x ∧ x ≤ 1/2) :
    3*w/4 ≤ w*(1-x^2) ∧ w*(1-x^2) ≤ w ∧ w*(1-x^2) ≤ a ∧ 0 ≤ x := by
  have hx : 0 ≤ height w a := Real.sqrt_nonneg _
  have hx' := hx.trans h.1
  have hs : 1-a/w ≤ x^2 := by
    apply le_trans (le_max_left _ (0:ℝ))
    rw [← Real.sq_sqrt (le_max_right (1-a/w) 0)]
    exact pow_le_pow_left₀ hx h.1 2
  have hm : 1-x^2 ≤ a/w := by linarith
  rw [le_div_iff₀ hw] at hm
  have hs' : x^2 ≤ (1/2:ℝ)^2 := pow_le_pow_left₀ hx' h.2 2
  refine ⟨?_,?_,?_,hx'⟩ <;> linarith only [mul_le_mul_of_nonneg_left hs' hw.le,
    mul_nonneg hw.le (sq_nonneg x),hm]

private theorem weighted (hw : 0 < w) (h : x ≤ 1/2) (hx : 0 ≤ x)
    (hc : w*(1-x^2) ≤ c) : 0 ≤ (1-2*x)*(c-w*(1-x/2)) := by
  apply mul_nonneg (by linarith)
  linarith only [hc,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hx) hw.le]

/-- The scaled excess in the first two squared lengths is at most
4(2−w²). This controls the entire feasible region near the upper endpoint. -/
theorem Feasible.localization (h : Feasible w a b c) :
    3*w/4 ≤ a ∧ w*((a-3*w/4)+(b-3*w/4)) ≤ 4*(2-w^2) := by
  have hw := h.pos
  have hab := h.ab
  have hbc := h.bc
  have hac := hab.trans hbc
  obtain ⟨i,j,k,hi,hj,hk,hs⟩ := enlarge h.cap
    ((height_le hw hab).trans h.cap) ((height_le hw hac).trans h.cap) h.total
  obtain ⟨ai,bi,ci,pi⟩ := bounds hw hi
  obtain ⟨aj,bj,cj,pj⟩ := bounds hw hj
  obtain ⟨ak,bk,ck,pk⟩ := bounds hw hk
  have hlow := ai.trans ci
  refine ⟨hlow,?_⟩
  have gap := D_gap (m:=w/2) ci cj ck (by linarith) (by linarith) h.triangle
    (by linarith) (by linarith) (by linarith)
  rw [h.area, show D (w*(1-i^2)) (w*(1-j^2)) (w*(1-k^2)) =
    w^2 * D (1-i^2) (1-j^2) (1-k^2) by unfold D; ring] at gap
  let P := 1-2*(i^2+j^2+k^2)
  have hP : 0 ≤ P := by
    unfold P
    linarith only [hs,mul_le_mul_of_nonneg_left hi.2 pi,
      mul_le_mul_of_nonneg_left hj.2 pj,mul_le_mul_of_nonneg_left hk.2 pk]
  have hprod : 0 ≤ (1-2*i)*(1-2*j)*(1-2*k) :=
    mul_nonneg (mul_nonneg (by linarith [hi.2]) (by linarith [hj.2])) (by linarith [hk.2])
  have lower : 2+P ≤ 4*D (1-i^2) (1-j^2) (1-k^2) := by
    rw [D_identity hs]
    unfold P
    linarith only [hprod]
  have h₃ : w*(1-P/2) ≤ c := by
    unfold P
    linarith only [weighted hw hi.2 pi (ci.trans hac), weighted hw hj.2 pj (cj.trans hbc),
      weighted hw hk.2 pk ck, congrArg (fun m => c*m) hs, congrArg (fun m => w*m) hs]
  have he : (a-3*w/4)+(b-3*w/4) ≤
      (a-w*(1-i^2))+(b-w*(1-j^2))+(c-w*(1-k^2))+w*P := by
    unfold P at h₃ ⊢
    linarith only [h₃]
  linarith only [gap,mul_le_mul_of_nonneg_left lower (sq_nonneg w),
    mul_nonneg (sq_nonneg w) hP, mul_le_mul_of_nonneg_left he hw.le]

private theorem root_sq : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)

theorem Feasible.endpoint (h : Feasible w a b c) :
    w ≤ Real.sqrt 2 ∧ (w = Real.sqrt 2 ↔ a = 3*w/4 ∧ b = 3*w/4 ∧ c = w) := by
  obtain ⟨hl,hg⟩ := h.localization
  have hw := h.pos
  have hab := h.ab
  have hs : 0 ≤ (a-3*w/4)+(b-3*w/4) := by linarith
  have hw₂ : w^2 ≤ 2 := by linarith only [hg,mul_nonneg hw.le hs]
  refine ⟨(Real.le_sqrt hw.le (by norm_num)).mpr hw₂,?_⟩
  have he := h.area
  have ht := h.triangle
  constructor
  · intro eq
    have hsq : w^2 = 2 := eq ▸ root_sq
    have h₀ : (a-3*w/4)+(b-3*w/4) ≤ 0 := by
      apply nonpos_of_mul_nonpos_right _ hw
      linarith only [hg,hsq]
    have ha : a = 3*w/4 := by linarith
    have hb : b = 3*w/4 := by linarith
    refine ⟨ha,hb,?_⟩
    rw [D,ha,hb] at he
    have hprod : (c-w)*(2*w-c) = 0 := by linarith only [hsq,he]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (by linarith))
  · rintro ⟨ha,hb,hc⟩
    rw [D,ha,hb,hc] at he
    nlinarith only [hw,he,root_sq,Real.sqrt_nonneg 2]

/-- A uniform bound on the scaled domain in the upper-tail integral. -/
theorem Feasible.scaled_bound (h : Feasible w a b c) (hw : 1 ≤ w) :
    (a-3*w/4)+(b-3*w/4) ≤ 10*(Real.sqrt 2-w) := by
  have h₁ : Real.sqrt 2 + w ≤ 5*w/2 := by nlinarith [root_sq]
  apply le_of_mul_le_mul_left _ h.pos
  linarith only [h.localization.2,root_sq,
    mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr h.endpoint.1)]

private theorem height_low (hw : 0 < w) : height w (3*w/4) = 1/2 := by
  unfold height
  rw [show 1-3*w/4/w = 1/4 by field_simp; ring,max_eq_left (by norm_num)]
  nlinarith [Real.sqrt_nonneg (1/4), Real.sq_sqrt (show (0:ℝ) ≤ 1/4 by norm_num)]

private theorem height_top (hw : 0 < w) : height w w = 0 := by
  simp [height,div_self hw.ne']

theorem Feasible.endpoint_heights (h : Feasible w a b c) (he : w = Real.sqrt 2) :
    height w a = 1/2 ∧ height w b = 1/2 ∧ height w c = 0 := by
  obtain ⟨ha,hb,hc⟩ := h.endpoint.2.mp he
  rw [ha,hb,hc,height_low h.pos,height_top h.pos]
  trivial

/-- Circular distance from zero for an argument in [0,1]. -/
def arc (s : ℝ) := min s (1-s)

private theorem arc_sum (s t : ℝ) : arc s + arc t + arc |s-t| ≤ 1 := by
  unfold arc
  rcases le_total s t with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [min_le_left s (1-s),min_le_right t (1-t),
      min_le_left (-(s-t)) (1-(-(s-t)))]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [min_le_right s (1-s),min_le_left t (1-t),
      min_le_left (s-t) (1-(s-t))]

variable {s t : ℝ}

/-- Three necessary distance tests for shifts represented in [0,1]. -/
def Shifts (w x y s t : ℝ) : Prop :=
  height w (1/y) ≤ arc s ∧ height w ((x^2+y^2)/y) ≤ arc t ∧
    height w (((1-x)^2+y^2)/y) ≤ arc |s-t|

theorem Shifts.feasible (h : Shifts w x y s t) (hw : 0 < w)
    (hx : 0 ≤ x) (hx' : x ≤ 1/2) (hy : 0 < y) (hxy : 1 ≤ x^2+y^2) :
    Feasible w (1/y) ((x^2+y^2)/y) (((1-x)^2+y^2)/y) := by
  refine ⟨hw,(div_le_div_iff_of_pos_right hy).mpr hxy,?_,?_,?_,?_,?_⟩
  · exact (div_le_div_iff_of_pos_right hy).mpr (by linarith only [hx'])
  · rw [← add_div]
    exact (div_le_div_iff_of_pos_right hy).mpr (by linarith only [hx])
  · unfold D
    field_simp
    ring
  · exact h.1.trans (min_le_iff.mpr (by by_cases hs : s ≤ 1/2 <;> [left;right] <;> linarith))
  · exact (add_le_add (add_le_add h.1 h.2.1) h.2.2).trans (arc_sum s t)

/-- At equality both shifts are uniquely determined, as is the reduced
planar basis in the folded fundamental domain. -/
theorem Shifts.endpoint (h : Shifts w x y s t) (hw : 0 < w)
    (hx : 0 ≤ x) (hx' : x ≤ 1/2) (hy : 0 < y) (hxy : 1 ≤ x^2+y^2) :
    w ≤ Real.sqrt 2 ∧ (w = Real.sqrt 2 →
      x = 1/3 ∧ y = 2*Real.sqrt 2/3 ∧ s = 1/2 ∧ t = 1/2) := by
  have f := h.feasible hw hx hx' hy hxy
  refine ⟨f.endpoint.1,?_⟩
  intro he
  obtain ⟨ha,hb,hc⟩ := f.endpoint.2.mp he
  rw [div_eq_iff hy.ne'] at ha hb hc
  have hsq : w^2 = 2 := he ▸ root_sq
  have ht (r : ℝ) (hr : 1/2 ≤ arc r) : r = 1/2 := by
    obtain ⟨h₁,h₂⟩ := le_min_iff.mp hr
    linarith
  obtain ⟨es,et,_⟩ := f.endpoint_heights he
  refine ⟨by linarith only [ha,hb,hc],?_,ht s (es ▸ h.1),ht t (et ▸ h.2.1)⟩
  rw [← he]
  linarith only [congrArg (fun a => w*a) ha,congrArg (fun a => a*y) hsq]

/-- The extremal point belongs to the folded domain and passes all three
shift tests. Sufficiency for the entire lattice is a separate argument. -/
theorem Shifts.attained :
    (1/3:ℝ)^2 + (2*Real.sqrt 2/3)^2 = 1 ∧
    Shifts (Real.sqrt 2) (1/3) (2*Real.sqrt 2/3) (1/2) (1/2) := by
  have hw : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hy : 0 < 2*Real.sqrt 2/3 := by linarith
  have hxy : (1/3:ℝ)^2 + (2*Real.sqrt 2/3)^2 = 1 := by linarith only [root_sq]
  have ha : 1/(2*Real.sqrt 2/3) = 3*Real.sqrt 2/4 :=
    (div_eq_iff hy.ne').mpr (by linarith only [root_sq])
  have hc : ((1-1/3)^2 + (2*Real.sqrt 2/3)^2)/(2*Real.sqrt 2/3) = Real.sqrt 2 :=
    (div_eq_iff hy.ne').mpr (by linarith only [root_sq])
  refine ⟨hxy,?_⟩
  rw [Shifts,hxy,ha,hc,height_low hw,height_top hw]
  norm_num [arc]

end
end GrossCrossings.Directional.Haar
