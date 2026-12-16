import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimizing the delay bound for unequal minima

The variables are real. For a plane of determinant 4jp, the normalized
shorter and longer squared minima are a and b, in units of √(jp).
The variable z is k divided by the fourth root of p. The objective bounds
the delayed norm after subtracting a quarter of the longer minimum and
dividing by p to the power 3/4. The geometric reduction and the arithmetic
construction of near-optimal lattices are separate arguments.
-/

namespace GrossCrossings.Directional.DelayOpt
open Real

noncomputable section

def M : ℝ := 4 / √3
def C : ℝ := √(64 / (13 * √3))

def envelope (a b j z : ℝ) : ℝ :=
  min (z*a / √j) (1/z + z/(b*√j))

structure Feasible (a b j z : ℝ) : Prop where
  pos : 0 < a
  ordered : a ≤ b
  area : 4 ≤ a*b
  hermite : a ≤ M
  index : 1 ≤ j
  scale : 0 < z
  reduced : 3*z^2 ≤ b*√j

variable {a b j z : ℝ}

private theorem m_facts : 3*M^2 = 16 ∧ 13/6 < M ∧ M < 3 := by
  have hp : 0 < M := by unfold M; positivity
  have hm : 3*M^2 = 16 := by
    unfold M
    rw [div_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  exact ⟨hm, by nlinarith only [hp,hm], by nlinarith only [hp,hm]⟩

private theorem c_sq : 13*C^2 = 16*M := by
  unfold C M
  rw [sq_sqrt (by positivity)]
  ring

/-- Eliminate the scale by multiplying the two obstructions by
nonnegative factors. At equality the first obstruction is active. -/
private theorem scale_free {t h : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (hz : 0 < z) (hs : 3*z^2 ≤ b*t) (hh : 0 < h)
    (h₁ : h ≤ z*a/t) (h₂ : h ≤ 1/z+z/(b*t)) :
    h^2*t*(a*b-1) ≤ a^2*b ∧
      (h^2*t*(a*b-1) = a^2*b → h*t = z*a) := by
  have f : 0 ≤ z*a-h*t := sub_nonneg.mpr ((le_div_iff₀ ht).mp h₁)
  have g : 0 ≤ b*t+z^2-h*z*b*t := by
    field_simp at h₂
    linarith only [h₂]
  have d : 0 < a*b-h*z := by
    apply pos_of_mul_pos_left _ ht.le
    linarith only [mul_nonneg f hz.le,
      mul_pos ha (show 0 < b*t-z^2 by nlinarith only [hs,hz])]
  have key : (a^2*b-h^2*t*(a*b-1))*z =
      h*a*(b*t+z^2-h*z*b*t) + (z*a-h*t)*(a*b-h*z) := by ring
  have hg := mul_nonneg (mul_pos hh ha).le g
  constructor
  · apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left _ hz
    rw [key]
    exact add_nonneg hg (mul_nonneg f d.le)
  · intro he
    by_contra hn
    have hf : 0 < z*a-h*t := lt_of_le_of_ne f (fun h' => hn (sub_eq_zero.mp h'.symm).symm)
    rw [he, sub_self, zero_mul] at key
    linarith only [key,hg,mul_pos hf d]

/-- Compare the two regions separated by a = 2. In the larger
region the defect factors into two terms with strictly positive
multipliers. -/
private theorem planar (hf : Feasible a b j z) :
    13*(a^2*b) ≤ 16*M*(a*b-1) ∧
      (13*(a^2*b) = 16*M*(a*b-1) → a = M ∧ b = M) := by
  obtain ⟨hm,hl,hu⟩ := m_facts
  have hd := hf.area
  have ha := hf.pos
  have hb := hf.ordered
  have hm' := hf.hermite
  by_cases h : a ≤ 2
  · have hlt : 13*(a^2*b) < 16*M*(a*b-1) := by
      linarith only [hd,mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ a*b by linarith only [hd]),
        mul_pos (sub_pos.mpr hl) (show 0 < a*b-1 by linarith only [hd])]
    exact ⟨hlt.le,fun e => (hlt.ne e).elim⟩
  have hp : 0 < 13*a^2-3*M*a-16 := by
    nlinarith only [h, mul_pos (sub_pos.mpr hu) ha]
  have hq : 0 < a*(16*M-13*a) := by
    exact mul_pos ha (by linarith only [hm',hl])
  have key : 16*M*(a*b-1) - 13*(a^2*b) =
      (M-a)*(13*a^2-3*M*a-16) + (b-a)*(a*(16*M-13*a)) := by
    linarith only [congrArg (fun x : ℝ => a*x) hm]
  have hx := mul_nonneg (sub_nonneg.mpr hm') hp.le
  have hy := mul_nonneg (sub_nonneg.mpr hb) hq.le
  constructor
  · linarith only [key,hx,hy]
  · intro he
    have eq₁ : a = M := by
      by_contra hne
      linarith only [he,key,hy,mul_pos (sub_pos.mpr (lt_of_le_of_ne hm' hne)) hp]
    have eq₂ : b = a := by
      by_contra hne
      linarith only [he,key,hx,mul_pos (sub_pos.mpr (lt_of_le_of_ne hb (Ne.symm hne))) hq]
    exact ⟨eq₁,eq₂.trans eq₁⟩

private theorem c_pos : 0 < C := by unfold C; positivity

/-- The square of the envelope gains a factor 1/√j at index j.
Equality in the unweighted bound forces a unique set of parameters. -/
theorem sharp_with_index (hf : Feasible a b j z) :
    envelope a b j z ^ 2 * √j ≤ C^2 ∧
      (envelope a b j z = C → j = 1 ∧ a = M ∧ b = M ∧ 13*z^2 = 3*M) := by
  have ha := hf.pos
  have hb := lt_of_lt_of_le ha hf.ordered
  have hz := hf.scale
  have hu : 1 ≤ √j := by
    simpa using Real.sqrt_le_sqrt hf.index
  have ht : 0 < √j := lt_of_lt_of_le zero_lt_one hu
  have hh : 0 < envelope a b j z := by unfold envelope; positivity
  have hk : 0 < a*b-1 := by linarith only [hf.area]
  obtain ⟨hs,hs'⟩ := scale_free ha hb ht hz hf.reduced hh
    (min_le_left _ _) (min_le_right _ _)
  obtain ⟨hp,hp'⟩ := planar hf
  have hc := congrArg (fun x : ℝ => x*(a*b-1)) c_sq
  have bound : envelope a b j z ^ 2 * √j ≤ C^2 := by
    apply le_of_mul_le_mul_right _ hk
    linarith only [hs,hp,hc]
  refine ⟨bound,?_⟩
  intro he
  rw [he] at bound
  have hu' : √j = 1 := by
    apply le_antisymm _ hu
    apply le_of_mul_le_mul_left _ (pow_pos c_pos 2)
    rwa [mul_one]
  have hj : j = 1 := by
    simpa only [hu',one_pow] using (Real.sq_sqrt (show 0 ≤ j by linarith only [hf.index])).symm
  rw [he,hu',mul_one] at hs
  obtain ⟨h₁,h₂⟩ := hp' (by linarith only [hs,hp,hc])
  have heq := hs' (by rw [he,hu',mul_one]; linarith only [hs,hp,hc])
  rw [he,hu',mul_one,h₁] at heq
  have he₂ : C^2 = z^2*M^2 := by rw [heq,mul_pow]
  refine ⟨hj,h₁,h₂,?_⟩
  linarith only [he₂,c_sq,congrArg (fun x : ℝ => z^2*x) m_facts.1]

/-- The constant in the upper bound for the normalized unequal-minimum
delay, after subtracting the additive error. -/
theorem bound (hf : Feasible a b j z) :
    min (z*a / √j) (1/z + z/(b*√j)) ≤ √(64 / (13 * √3)) := by
  change envelope a b j z ≤ C
  have hu : 1 ≤ √j := by
    simpa using Real.sqrt_le_sqrt hf.index
  have hh := (sharp_with_index hf).1
  have hh' := mul_le_mul_of_nonneg_left hu (sq_nonneg (envelope a b j z))
  nlinarith only [hh,hh',c_pos]

/-- Equality occurs exactly where the two obstructions balance. -/
theorem equality_iff (hf : Feasible a b j z) :
    envelope a b j z = C ↔ j = 1 ∧ a = M ∧ b = M ∧ 13*z^2 = 3*M := by
  refine ⟨(sharp_with_index hf).2,?_⟩
  rintro ⟨rfl,rfl,rfl,he⟩
  have hz := hf.scale
  have hm := hf.pos
  have h₁ : (z*M)^2 = C^2 := by
    rw [mul_pow]
    linarith only [c_sq,he,congrArg (fun x : ℝ => z^2*x) m_facts.1]
  have h₂ : 1/z + z/M = z*M := by
    field_simp
    linarith only [he,congrArg (fun x : ℝ => z^2*x) m_facts.1]
  have h₃ : z*M = C := by nlinarith only [h₁,c_pos,mul_pos hz hm]
  unfold envelope
  rw [sqrt_one,mul_one,div_one,h₂,min_self,h₃]

/-- The continuous model actually attains the bound. -/
theorem attained :
    Feasible M M 1 (√(3*M/13)) ∧ envelope M M 1 (√(3*M/13)) = C := by
  have hm : 0 < M := by unfold M; positivity
  have he : 13*(√(3*M/13))^2 = 3*M := by
    rw [sq_sqrt (by positivity)]
    ring
  have hf : Feasible M M 1 (√(3*M/13)) := by
    refine ⟨hm,le_rfl,?_,le_rfl,le_rfl,by positivity,?_⟩
    · nlinarith only [m_facts.1]
    · rw [sqrt_one]
      linarith only [he,hm]
  exact ⟨hf,(equality_iff hf).mpr ⟨rfl,rfl,rfl,he⟩⟩

end
end GrossCrossings.Directional.DelayOpt
