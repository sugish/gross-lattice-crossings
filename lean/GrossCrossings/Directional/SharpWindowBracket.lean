import GrossCrossings.Directional.SharpWindowTest

/-!
# Upper and lower tests simultaneous in the scale

Fix the accuracy first. The same two tests work for all scale
parameters sufficiently close to one. The left endpoint is excluded
and the right endpoint is included in the target interval.
-/

namespace GrossCrossings.Directional.SharpWindow

open Set MeasureTheory
noncomputable section

variable {a b η q : ℝ}

theorem endpoints (ha : 0 < a) (hab : a < b) (hq : |q-1| ≤ η/b) :
    |a*q-a| ≤ η ∧ |b*q-b| ≤ η := by
  have hb := ha.trans hab
  have ht := (le_div_iff₀ hb).mp hq
  rw [show a*q-a = (q-1)*a by ring, show b*q-b = (q-1)*b by ring,
    abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
  exact ⟨(mul_le_mul_of_nonneg_left hab.le (abs_nonneg _)).trans ht, ht⟩

theorem exists_tests (ha : 0 < a) (hab : a < b) (hη : 0 < η)
    (h₁ : 2*η < a) (h₂ : 4*η < b-a) :
    ∃ f g : ℝ → ℝ, Good f ∧ Good g ∧
      ∀ q : ℝ, |q-1| ≤ η/b →
        f ≤ cut a b q ∧ cut a b q ≤ g ∧
        (b-a)*q - 6*η ≤ (∫ x : ℝ, f x) ∧ (∫ x : ℝ, g x) ≤ (b-a)*q + 6*η := by
  let c := (a+b)/2
  let r := (b-a)/2
  let f : ContDiffBump c := ⟨r-2*η,r-η,by unfold r; linarith,by linarith⟩
  let g : ContDiffBump c := ⟨r+η,r+2*η,by unfold r; linarith,by linarith⟩
  have hc : c-r = a := by unfold c r; ring
  have hd : c+r = b := by unfold c r; ring
  refine ⟨f, g, good_bump f (by change r-η < c; linarith),
    good_bump g (by change r+2*η < c; linarith), ?_⟩
  intro q hq
  obtain ⟨hu,hv⟩ := endpoints ha hab hq
  rw [abs_le] at hu hv
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    unfold cut
    by_cases hx : x ∈ Ioc (a*q) (b*q)
    · rw [indicator_of_mem hx]
      exact f.le_one
    have he : f.rOut ≤ dist x c := by
      change r-η ≤ dist x c
      rw [Real.dist_eq]
      by_contra! hn
      rw [abs_lt] at hn
      exact hx ⟨by linarith, by linarith⟩
    rw [indicator_of_notMem hx, f.zero_of_le_dist he]
  · intro x
    unfold cut
    by_cases hx : x ∈ Ioc (a*q) (b*q)
    · have he : x ∈ Metric.closedBall c g.rIn := by
        rw [Real.closedBall_eq_Icc]
        change c-(r+η) ≤ x ∧ x ≤ c+(r+η)
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [indicator_of_mem hx, g.one_of_mem_closedBall he]
      exact le_rfl
    rw [indicator_of_notMem hx]
    exact g.nonneg
  · apply le_trans _ (bump_mass f).1
    change _ ≤ 2*(r-2*η)
    linarith
  apply le_trans (bump_mass g).2
  change 2*(r+2*η) ≤ _
  linarith

end
end GrossCrossings.Directional.SharpWindow
