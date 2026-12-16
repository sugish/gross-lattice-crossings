import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith

/-!
Discrete crossings for ratios of moving-window counts. Only a one-sided
bound is required on each step. The denominator may have downward jumps.
-/

open Filter Topology
namespace GrossCrossings.Directional

private theorem descending_crossing {f : ℕ → ℝ} {r : ℝ}
    (high : ∃ᶠ n in atTop, r < f n) (low : ∃ᶠ n in atTop, f n < r) (N : ℕ) :
    ∃ n ≥ N, r < f n ∧ f (n+1) ≤ r := by
  classical
  obtain ⟨a,ha,haa⟩ := frequently_atTop.mp high N
  obtain ⟨b,hb,hbb⟩ := frequently_atTop.mp low a
  have ex : ∃ m : ℕ, a ≤ m ∧ f m ≤ r := ⟨b,hb,hbb.le⟩
  obtain ⟨hm,hm'⟩ := Nat.find_spec ex
  have hlt : a < Nat.find ex := lt_of_le_of_ne hm (by
    intro e
    rw [← e] at hm'
    exact (not_lt_of_ge hm') haa)
  let n := Nat.find ex - 1
  have hn : n+1 = Nat.find ex := by omega
  refine ⟨n,by omega,?_,by rwa [hn]⟩
  exact lt_of_not_ge fun h => Nat.find_min ex (show n < Nat.find ex by omega)
    ⟨by omega,h⟩

variable {D W ε : ℕ → ℝ} {r : ℝ}

/-- If a positive level is crossed arbitrarily late in both directions,
the values just after downward crossings come arbitrarily close to it.
Neither monotonicity of W nor an upper step bound on D is assumed. -/
theorem window_crossing (hr : 0 < r)
    (hW : Tendsto W atTop atTop) (he : Tendsto ε atTop (𝓝 0))
    (hD : ∀ᶠ n in atTop, D n - 1 ≤ D (n+1))
    (hstep : ∀ᶠ n in atTop, W (n+1) ≤ (1+ε n)*W n)
    (high : ∃ᶠ n in atTop, r < D n / W n)
    (low : ∃ᶠ n in atTop, D n / W n < r) :
    MapClusterPt r atTop (fun n => D n / W n) := by
  rw [mapClusterPt_iff_frequently]
  intro s hs
  obtain ⟨η,hη,hball⟩ := Metric.mem_nhds_iff.mp hs
  let δ := min η r
  have hδ : 0 < δ := lt_min hη hr
  have hδr : 0 ≤ r-δ := sub_nonneg.mpr (min_le_right _ _)
  have hlim : Tendsto (fun n => (r-δ)*(1+ε n)+1/W n) atTop
      (𝓝 ((r-δ)*(1+0)+0)) :=
    (tendsto_const_nhds.mul (tendsto_const_nhds.add he)).add
      (tendsto_const_nhds.div_atTop hW)
  have hsmall := hlim.eventually (gt_mem_nhds (show (r-δ)*(1+0)+0 < r by linarith))
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((hW.eventually (eventually_gt_atTop 0)).and (hD.and (hstep.and hsmall)))
  rw [frequently_atTop]
  intro M
  obtain ⟨n,hn,hi,lo⟩ := descending_crossing (f := fun i => D i / W i) high low (max N M)
  obtain ⟨hw,hd,hu,hc⟩ := hN n (by omega)
  have hw' : 0 < W (n+1) := (hN (n+1) (by omega)).1
  have hnear : r-δ < D (n+1)/W (n+1) := by
    apply (lt_div_iff₀ hw').mpr
    have ht := mul_lt_mul_of_pos_right hc hw
    change ((r-δ)*(1+ε n)+1/W n)*W n < r*W n at ht
    rw [add_mul,div_mul_cancel₀ _ hw.ne'] at ht
    have hh : r*W n < D n := (lt_div_iff₀ hw).mp hi
    linarith only [ht,hh,hd,mul_le_mul_of_nonneg_left hu hδr]
  refine ⟨n+1,by omega,hball ?_⟩
  change D (n+1)/W (n+1) ≤ r at lo
  rw [Metric.mem_ball,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr lo)]
  linarith only [hnear,show δ ≤ η from min_le_left _ _]

/-- Endpoint cluster values suffice for the whole closed interval. -/
theorem window_interval (hW : Tendsto W atTop atTop) (he : Tendsto ε atTop (𝓝 0))
    (hD : ∀ᶠ n in atTop, D n - 1 ≤ D (n+1))
    (hstep : ∀ᶠ n in atTop, W (n+1) ≤ (1+ε n)*W n)
    (hzero : MapClusterPt (0:ℝ) atTop (fun n => D n / W n))
    (hone : MapClusterPt (1:ℝ) atTop (fun n => D n / W n))
    (hr : r ∈ Set.Icc (0:ℝ) 1) :
    MapClusterPt r atTop (fun n => D n / W n) := by
  rcases hr.1.eq_or_lt with e | h₀
  · rwa [← e]
  rcases hr.2.eq_or_lt with e | h₁
  · rwa [e]
  apply window_crossing h₀ hW he hD hstep
  · exact mapClusterPt_iff_frequently.mp hone (Set.Ioi r) (Ioi_mem_nhds h₁)
  · exact mapClusterPt_iff_frequently.mp hzero (Set.Iio r) (Iio_mem_nhds h₀)

end GrossCrossings.Directional
