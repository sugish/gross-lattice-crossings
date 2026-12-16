import GrossCrossings.Directional.DelayOpt

/-!
# Stability near the sharp unequal-minimum delay

Write Δ = C² − H² for the squared deficit of any positive H below the
envelope. If Δ ≤ 1/6, the index, the normalized minima and the scale
are within explicit multiples of Δ of their extremal values. In
particular an integral index must be one throughout this range.
-/

namespace GrossCrossings.Directional.DelayOpt
open Real
noncomputable section

variable {a b j z h : ℝ}

private theorem shape_constants :
    3*M^2 = 16 ∧ 221/96 < M ∧ M < 3 ∧ 13*C^2 = 16*M ∧ 0 < C := by
  have hp : 0 < M := by unfold M; positivity
  have hm : 3*M^2 = 16 := by
    unfold M
    rw [div_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  refine ⟨hm, by nlinarith only [hp,hm], by nlinarith only [hp,hm], ?_, ?_⟩
  · unfold C M
    rw [sq_sqrt (by positivity)]
    ring
  · unfold C; positivity

/-- Keep the slack in the active constraint when eliminating the scale. -/
private theorem keep_slack (hf : Feasible a b j z) (hh : 0 < h)
    (he : h ≤ envelope a b j z) :
    h^2*(a*b-1) ≤ a^2*b ∧
      (z*a-h*√j)*(2/3*(a*b-1)) ≤ z*(a^2*b-h^2*(a*b-1)) := by
  have ha := hf.pos
  have hb := lt_of_lt_of_le ha hf.ordered
  have hz := hf.scale
  have ht : 1 ≤ √j := by simpa using Real.sqrt_le_sqrt hf.index
  have htp : 0 < √j := lt_of_lt_of_le zero_lt_one ht
  have hk : 0 < a*b-1 := by linarith only [hf.area]
  obtain ⟨hl,hr⟩ := le_min_iff.mp he
  have x : 0 ≤ z*a-h*√j := sub_nonneg.mpr ((le_div_iff₀ htp).mp hl)
  have y : 0 ≤ b*√j+z^2-h*z*b*√j := by
    field_simp at hr
    linarith only [hr]
  have m : 2/3*(a*b-1) ≤ a*b-h*z := by
    apply le_of_mul_le_mul_right _ htp
    linarith only [mul_nonneg x hz.le, mul_le_mul_of_nonneg_left hf.reduced ha.le, htp]
  have upper : (z*a-h*√j)*(2/3*(a*b-1)) ≤ z*(a^2*b-h^2*(a*b-1)) := by
    calc
      _ ≤ (z*a-h*√j)*(a*b-h*z) := mul_le_mul_of_nonneg_left m x
      _ ≤ z*(a^2*b-h^2*√j*(a*b-1)) := by linarith only [mul_nonneg (mul_pos hh ha).le y]
      _ ≤ _ := by
        have k := mul_nonneg (mul_nonneg (sq_nonneg h) (sub_nonneg.mpr ht)) hk.le
        linarith only [mul_nonneg hz.le k]
  refine ⟨?_,upper⟩
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ hz
  exact le_trans (mul_nonneg x (by positivity)) upper

private theorem defect (hf : Feasible a b j z) (hh : 8/3 < h^2)
    (hδ : C^2-h^2 ≤ 1/6) (hx : h^2*(a*b-1) ≤ a^2*b) :
    a^2*b ≤ C^2*(a*b-1) ∧ M-a ≤ 13*(C^2-h^2)/3 ∧ b-a ≤ 26*(C^2-h^2)/3 := by
  obtain ⟨hm,hl,hu,hc,_⟩ := shape_constants
  have hd := hf.area
  have hk : 0 < a*b-1 := by linarith only [hd]
  have ha := hf.pos
  have hb := hf.ordered
  have hm' := hf.hermite
  have h₂ : 2 < a := by
    by_contra! h
    linarith only [hx,hd,mul_lt_mul_of_pos_right hh hk,
      mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ a*b by linarith only [hd])]
  have hp : 13 ≤ 13*a^2-3*M*a-16 := by
    nlinarith only [h₂,mul_pos (sub_pos.mpr hu) ha]
  have hq : 13 ≤ a*(16*M-13*a) := by
    calc
      _ = 2*(13/2 : ℝ) := by norm_num
      _ ≤ _ := mul_le_mul h₂.le (by linarith only [hm',hl]) (by norm_num) ha.le
  have key : (M-a)+(b-a) ≤ C^2*(a*b-1)-a^2*b := by
    linarith only [congrArg (fun x : ℝ => a*x) hm,congrArg (fun x : ℝ => x*(a*b-1)) hc,
      mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hm'),
      mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hb)]
  have hi : a^2*b ≤ C^2*(a*b-1) := by linarith only [key,hm',hb]
  have hδ₀ : 0 ≤ C^2-h^2 := by
    apply nonneg_of_mul_nonneg_left _ hk
    linarith only [hi,hx]
  have ht : a*b-1 ≤ 13/3+3*(b-a) := by
    linarith only [hm,pow_le_pow_left₀ ha.le hm' 2,
      mul_le_mul_of_nonneg_right (le_trans hm' hu.le) (sub_nonneg.mpr hb)]
  have hc' : M-a+(b-a)/2 ≤ 13*(C^2-h^2)/3 := by
    linarith only [key,hx,mul_le_mul_of_nonneg_left ht hδ₀,
      mul_le_mul_of_nonneg_right hδ (sub_nonneg.mpr hb)]
  exact ⟨hi,by linarith only [hc',hb],by linarith only [hc',hm']⟩

/-- Quantitative localization. The same deficit controls all four variables,
even when the given lower value h is strictly below the envelope. -/
theorem stable (hf : Feasible a b j z) (hh : 0 < h)
    (he : h ≤ envelope a b j z) (hδ : C^2-h^2 ≤ 1/6) :
    j-1 ≤ C^2-h^2 ∧ M-a ≤ 13*(C^2-h^2)/3 ∧
      b-a ≤ 26*(C^2-h^2)/3 ∧ |z-C/M| ≤ 6*(C^2-h^2) := by
  obtain ⟨_,hl,hu,hc,hcp⟩ := shape_constants
  have hm : 0 < M := by linarith only [hl]
  have h₀ : 8/3 < h^2 := by linarith only [hl,hc,hδ]
  have h₁ : 1 < h := by nlinarith only [h₀,hh]
  have hle : h ≤ C := he.trans (bound hf)
  have hd : 0 ≤ C^2-h^2 := sub_nonneg.mpr (pow_le_pow_left₀ hh.le hle 2)
  have ht : 1 ≤ √j := by simpa using Real.sqrt_le_sqrt hf.index
  have ht₁ : 0 ≤ √j-1 := sub_nonneg.mpr ht
  have hk : 0 < a*b-1 := by linarith only [hf.area]
  have hbound : h^2*√j ≤ C^2 :=
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.le he 2) (sqrt_nonneg j))
      (sharp_with_index hf).1
  have hts : √j-1 ≤ 3*(C^2-h^2)/8 := by
    linarith only [hbound,mul_le_mul_of_nonneg_right h₀.le ht₁]
  have hj : j-1 ≤ C^2-h^2 := by
    have ht' : √j+1 ≤ 8/3 := by linarith only [hts,hδ]
    linarith only [hts,mul_le_mul_of_nonneg_left ht' ht₁,
      sq_sqrt (show 0 ≤ j by linarith only [hf.index])]
  obtain ⟨hx,hy⟩ := keep_slack hf hh he
  obtain ⟨hup,hma,hba⟩ := defect hf h₀ hδ hx
  refine ⟨hj,hma,hba,?_⟩
  have hz := hf.scale
  have h₂ : z ≤ 2 := by
    have hb : b ≤ 5 := by linarith only [hba,hδ,hu,hf.hermite]
    have ht' : √j ≤ 2 := by linarith only [hts,hδ]
    have : b*√j ≤ 5*2 := mul_le_mul hb ht' (sqrt_nonneg j) (by norm_num)
    nlinarith only [hf.reduced,this]
  have h₃ : z*a-h*√j ≤ 3*z*(C^2-h^2)/2 := by
    apply le_of_mul_le_mul_right _ hk
    linarith only [hy,mul_le_mul_of_nonneg_left hup hz.le]
  have h₄ : h*√j-h ≤ C^2-h^2 := by
    linarith only [hbound,mul_nonneg (show 0 ≤ h^2-h by nlinarith only [h₁]) ht₁]
  have hs : z*M-C ≤ 13*(C^2-h^2) := by
    linarith only [h₃,h₄,hle,mul_le_mul_of_nonneg_left hma hz.le,
      mul_le_mul_of_nonneg_right h₂ hd,hd]
  have h₅ : h ≤ z*M := by
    have ht' := (le_div_iff₀ (by linarith only [ht] : 0 < √j)).mp (le_min_iff.mp he).1
    linarith only [ht',mul_nonneg hh.le ht₁,mul_le_mul_of_nonneg_left hf.hermite hz.le]
  have h₆ : C-z*M ≤ C^2-h^2 := by
    linarith only [h₅,mul_nonneg (sub_nonneg.mpr hle)
      (show 0 ≤ C+h-1 by linarith only [hcp,h₁])]
  have h₇ : 13*(C^2-h^2) ≤ 6*(C^2-h^2)*M := by
    linarith only [mul_le_mul_of_nonneg_left (show 13/6 ≤ M by linarith only [hl]) hd]
  apply abs_le.mpr
  constructor <;> apply le_of_mul_le_mul_right _ hm <;>
    rw [sub_mul,div_mul_cancel₀ _ hm.ne'] <;> linarith only [hs,h₆,h₇,hd]

/-- Even the fixed gap 1/6 is sufficient for index rigidity. -/
theorem index_one {n : ℕ} (hf : Feasible a b n z) (hh : 0 < h)
    (he : h ≤ envelope a b n z) (hδ : C^2-h^2 ≤ 1/6) : n = 1 := by
  have hlo : 1 ≤ n := by exact_mod_cast hf.index
  have hhi : (n : ℝ) < 2 := by linarith only [(stable hf hh he hδ).1,hδ]
  have hhi' : n < 2 := by exact_mod_cast hhi
  exact le_antisymm (Nat.le_of_lt_succ hhi') hlo

end
end GrossCrossings.Directional.DelayOpt
