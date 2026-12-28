import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp

/-! # Integrating the moving positive-part comparison on the cube -/

noncomputable section

namespace GrossCrossings.Directional.TriangleOnset

open MeasureTheory Set Filter
open scoped Topology

/-- We keep oriented one-dimensional integrals, to make the later
change from lengths to deficits explicit. -/
def triple (B : ℝ) (f : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  ∫ x in (0:ℝ)..B, ∫ y in (0:ℝ)..B, ∫ z in (0:ℝ)..B, f x y z

def cube (B : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Icc 0 B ×ˢ (Icc 0 B ×ˢ Icc 0 B)

def uncurried (f : ℝ → ℝ → ℝ → ℝ) (p : ℝ × ℝ × ℝ) := f p.1 p.2.1 p.2.2

theorem compact_cube (B : ℝ) : IsCompact (cube B) :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

theorem triple_eq {f : ℝ → ℝ → ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : Continuous (uncurried f)) :
    triple B f = ∫ p in cube B, uncurried f p := by
  have hi : IntegrableOn (uncurried f) (cube B) :=
    hf.continuousOn.integrableOn_compact (compact_cube B)
  rw [Measure.volume_eq_prod] at hi
  have hy (x : ℝ) : IntegrableOn (fun p : ℝ × ℝ => uncurried f (x,p))
      (Icc 0 B ×ˢ Icc 0 B) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hf.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  rw [Measure.volume_eq_prod, cube, setIntegral_prod _ hi]
  simp_rw [Measure.volume_eq_prod ℝ ℝ, setIntegral_prod _ (hy _)]
  unfold triple
  simp_rw [intervalIntegral.integral_of_le hB, integral_Icc_eq_integral_Ioc]
  rfl

theorem triple_mono {f g : ℝ → ℝ → ℝ → ℝ}
    (hf : Continuous (uncurried f)) (hg : Continuous (uncurried g))
    (h : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, ∀ z ∈ Icc (0:ℝ) 1,
      f x y z ≤ g x y z) : triple 1 f ≤ triple 1 g := by
  rw [triple_eq zero_le_one hf, triple_eq zero_le_one hg]
  apply setIntegral_mono_on (hf.continuousOn.integrableOn_compact (compact_cube 1))
    (hg.continuousOn.integrableOn_compact (compact_cube 1)) (compact_cube 1).measurableSet
  exact fun p hp => h p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2

theorem step {m u : ℝ} (hm : 0 < m) (hu : u ≤ m) (n : ℕ) (hn : 0 < n) :
    (∫ x in (0:ℝ)..1, (max (u - m*x) 0)^n) =
      m⁻¹ * ((max u 0)^(n+1) / ((n:ℝ)+1)) := by
  rw [intervalIntegral.integral_comp_sub_mul (fun t : ℝ => (max t 0)^n) hm.ne' u,
    smul_eq_mul, mul_one, mul_zero, sub_zero]
  have hnz : n ≠ 0 := hn.ne'
  have hzero (a b : ℝ) (ha : a ≤ b) (hb : b ≤ 0) :
      (∫ t in a..b, (max t 0)^n) = 0 := by
    have h : EqOn (fun t : ℝ => (max t 0)^n) (fun _ => (0:ℝ)) (uIcc a b) := by
      rw [uIcc_of_le ha]
      intro t ht
      simp only [max_eq_right (ht.2.trans hb), zero_pow hnz]
    rw [intervalIntegral.integral_congr h]
    simp
  rcases le_total u 0 with he|he
  · rw [hzero _ _ (by linarith) he, max_eq_right he]
    simp
  have hc : Continuous (fun t : ℝ => (max t 0)^n) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (u-m) 0) (hc.intervalIntegrable 0 u),
    hzero _ _ (by linarith) le_rfl, zero_add, max_eq_left he]
  have h : EqOn (fun t : ℝ => (max t 0)^n) (fun t => t^n) (uIcc 0 u) := by
    rw [uIcc_of_le he]
    intro t ht
    simp only [max_eq_left ht.1]
  rw [intervalIntegral.integral_congr h, integral_pow]
  simp

def ramp (d m x y z : ℝ) : ℝ := max (d - m*(x+y+z)) 0

theorem ramp_continuous (d m : ℝ) : Continuous (uncurried (ramp d m)) := by
  unfold uncurried ramp
  fun_prop

theorem ramp_mass {m d : ℝ} (hm : 0 < m) (hd : 0 ≤ d) (hle : d ≤ m) :
    triple 1 (ramp d m) = d^4 / (24*m^3) := by
  have h₁ (x : ℝ) (hx : x ∈ uIcc (0:ℝ) 1) :
      (∫ y in (0:ℝ)..1, ∫ z in (0:ℝ)..1, ramp d m x y z) =
        m⁻¹ * (m⁻¹ * ((max (d-m*x) 0)^3 / 3) / 2) := by
    rw [uIcc_of_le zero_le_one] at hx
    have hdx : d - m*x ≤ m := by nlinarith [hx.1]
    have h₂ : EqOn (fun y : ℝ => ∫ z in (0:ℝ)..1, ramp d m x y z)
        (fun y => m⁻¹ * ((max (d-m*x-m*y) 0)^2 / 2)) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      intro y hy
      have hdy : d - m*x - m*y ≤ m := by nlinarith [hy.1]
      have h := step hm hdy 1 (by decide)
      simp only [ramp, show ∀ z, d - m*(x+y+z) = d-m*x-m*y-m*z from fun z => by ring]
      norm_num at h
      exact h
    rw [intervalIntegral.integral_congr h₂, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_div, step hm hdx 2 (by decide)]
    norm_num
  unfold triple
  rw [intervalIntegral.integral_congr h₁, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_div, step hm hle 3 (by decide), max_eq_left hd]
  norm_num
  ring

theorem triple_div (f : ℝ → ℝ → ℝ → ℝ) (c : ℝ) :
    triple 1 (fun x y z => f x y z / c) = triple 1 f / c := by
  unfold triple
  simp_rw [intervalIntegral.integral_div]

end GrossCrossings.Directional.TriangleOnset

end
