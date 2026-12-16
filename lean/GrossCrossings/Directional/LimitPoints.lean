import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.Linarith

/-!
Prime subsequences and the limiting argument for the directional ratio.
The input about the ratio consists of a geometric estimate in each
specified residue class and an eventual global lower bound.
The existence of the prime subsequences is proved here, using Dirichlet.
-/
open Filter Topology
namespace GrossCrossings.Directional

def AxisPrime (D : ℕ) : Prop := D.Prime ∧ 300 < D ∧ D % 24 = 23

/-- The special residue allows the choice u = 1. -/
def SieveClass (D p : ℕ) : Prop :=
  p % 8 = 1 ∧ (p+6) % D = 0 ∧
  ∀ q : ℕ, Nat.Prime q → q ≠ 2 → q ≤ 2*D → q ≠ D → p % q = 1

theorem axis_frequently : ∃ᶠ D in atTop, AxisPrime D := by
  rw [frequently_atTop]
  intro n
  obtain ⟨D, h, hD, hres⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max n 300) (q := 24) (a := 23)
      (by decide) (by decide)
  exact ⟨D, by omega, hD, by omega, hres⟩

theorem sieve_primes {D : ℕ} (hD : AxisPrime D) (n : ℕ) :
    ∃ p > n, p.Prime ∧ SieveClass D p := by
  obtain ⟨hd, h, _⟩ := hD
  let T := (Finset.range (2*D+1)).filter (fun q => q.Prime ∧ q ≠ D)
  let M := 8 * ∏ q ∈ T, q
  have hM : D.Coprime M := by
    apply Nat.Coprime.mul_right (Nat.coprime_of_lt_prime (by decide) (by omega) hd)
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    obtain ⟨hq', hn⟩ := (Finset.mem_filter.mp hq).2
    exact (Nat.coprime_primes hd hq').mpr (Ne.symm hn)
  have mpos : 0 < M := Nat.mul_pos (by decide) (Finset.prod_pos fun q hq =>
    (Finset.mem_filter.mp hq).2.1.pos)
  obtain ⟨a, ha, hb⟩ := Nat.chineseRemainder hM (D-6) 1
  have ha' : a.Coprime D := by
    rw [Nat.coprime_iff_gcd_eq_one, ha.gcd_eq]
    exact (Nat.coprime_of_lt_prime (by omega : D-6 ≠ 0) (by omega) hd).symm
  have hb' : a.Coprime M := by
    rw [Nat.coprime_iff_gcd_eq_one, hb.gcd_eq, Nat.gcd_one_left]
  obtain ⟨p, hp, hprime, hpmod⟩ := Nat.forall_exists_prime_gt_and_modEq n
    (Nat.mul_ne_zero hd.ne_zero mpos.ne') (ha'.mul_right hb')
  have pD := (hpmod.of_dvd (dvd_mul_right D M)).trans ha
  have pM := (hpmod.of_dvd (dvd_mul_left M D)).trans hb
  refine ⟨p, hp, hprime, pM.of_dvd (dvd_mul_right 8 _), ?_, ?_⟩
  · have h' := pD.add_right 6
    rw [Nat.sub_add_cancel (by omega : 6 ≤ D)] at h'
    exact h'.trans (show D ≡ 0 [MOD D] by simp [Nat.ModEq])
  · intro q hq _ hsize hne
    have hqT : q ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq, hne⟩
    have hqM : q ∣ M := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun i => i) hqT) _
    exact Eq.trans (pM.of_dvd hqM) (Nat.mod_eq_of_lt hq.one_lt)


/-- The filter ignores values at nonprimes, including zero. -/
def throughPrimes : Filter ℕ := atTop ⊓ 𝓟 {p : ℕ | p.Prime}

noncomputable def axisValue (D : ℕ) : ℝ := 1/6 + 25/(6*(D : ℝ))

/-- The geometric input on one progression. Its cutoff may depend on
both the fixed auxiliary prime D and the chosen tolerance. -/
def AxisEstimate (f : ℕ → ℝ) (D : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ p ≥ N, p.Prime → SieveClass D p →
    |f p - axisValue D| < ε

theorem axis_cluster {f : ℕ → ℝ} {D : ℕ} (hD : AxisPrime D)
    (h : AxisEstimate f D) : MapClusterPt (axisValue D) throughPrimes f := by
  rw [mapClusterPt_iff_frequently]
  intro s hs
  obtain ⟨ε,hε,hs'⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨N,hN⟩ := h ε hε
  rw [throughPrimes, frequently_inf_principal, frequently_atTop]
  intro n
  obtain ⟨p, hp, hprime, hclass⟩ := sieve_primes hD (max n N)
  refine ⟨p, by omega, hprime, hs' ?_⟩
  rw [Metric.mem_ball, Real.dist_eq]
  exact hN p (by omega) hprime hclass

theorem value_limit : Tendsto axisValue atTop (𝓝 (1/6 : ℝ)) := by
  have h : Tendsto (fun D : ℕ => (6 : ℝ) * D) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
  unfold axisValue
  simpa only [add_zero] using
    (tendsto_const_nhds (x := (1/6 : ℝ))).add
      ((tendsto_const_nhds (x := (25 : ℝ))).div_atTop h)

theorem value_strict : StrictAntiOn axisValue {D | AxisPrime D} := by
  intro m hm n _ hmn
  have hm0 : 0 < m := lt_trans (by decide : 0 < 300) hm.2.1
  exact add_lt_add_right (div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 25)
    (mul_pos (by norm_num : (0 : ℝ) < 6) (Nat.cast_pos.mpr hm0))
    (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hmn) (by norm_num : (0 : ℝ) < 6))) _

/-- An infinite set of distinct prime-subsequence limits, each larger
than 1/6. No global lower bound is needed here. -/
theorem infinite_values {f : ℕ → ℝ}
    (h : ∀ D, AxisPrime D → MapClusterPt (axisValue D) throughPrimes f) :
    Set.Infinite {x | (1/6 : ℝ) < x ∧ MapClusterPt x throughPrimes f} := by
  have hi : Set.Infinite {D | AxisPrime D} := Nat.frequently_atTop_iff_infinite.mp axis_frequently
  refine Set.Infinite.mono ?_ (Set.Infinite.image value_strict.injOn hi)
  rintro _ ⟨D, hD, rfl⟩
  have hpos : 0 < D := lt_trans (by decide : 0 < 300) hD.2.1
  refine ⟨?_, h D hD⟩
  exact lt_add_of_pos_right _ (div_pos (by norm_num)
    (mul_pos (by norm_num) (Nat.cast_pos.mpr hpos)))

theorem sixth_cluster {f : ℕ → ℝ}
    (h : ∀ D, AxisPrime D → MapClusterPt (axisValue D) throughPrimes f) :
    MapClusterPt (1/6 : ℝ) throughPrimes f := by
  have hc : IsClosed {x | MapClusterPt x throughPrimes f} :=
    isClosed_setOfPred_clusterPt
  exact hc.mem_of_frequently_of_tendsto (axis_frequently.mono h) value_limit

theorem liminf_sixth {f : ℕ → ℝ}
    (lower : ∃ N : ℕ, ∀ p ≥ N, p.Prime → (1/6 : ℝ) ≤ f p)
    (h : MapClusterPt (1/6 : ℝ) throughPrimes f) :
    liminf f throughPrimes = 1/6 := by
  obtain ⟨N, hN⟩ := lower
  have hge : ∀ᶠ p in throughPrimes, (1/6 : ℝ) ≤ f p := by
    rw [throughPrimes, eventually_inf_principal, eventually_atTop]
    exact ⟨N,hN⟩
  have hle : ∃ᶠ p in throughPrimes, f p ≤ 1 := by
    have hb := mapClusterPt_iff_frequently.mp h (Set.Iio 1) (Iio_mem_nhds (by norm_num))
    exact hb.mono fun _ hx => le_of_lt (Set.mem_Iio.mp hx)
  exact le_antisymm (h.liminf_le (isBoundedUnder_of_eventually_ge hge))
    (le_liminf_of_le (IsCoboundedUnder.of_frequently_le hle) hge)

theorem directional_limits {f : ℕ → ℝ}
    (lower : ∃ N : ℕ, ∀ p ≥ N, p.Prime → (1/6 : ℝ) ≤ f p)
    (upperLower : ∀ D, AxisPrime D → AxisEstimate f D) :
    liminf f throughPrimes = 1/6 ∧
    Set.Infinite {x | (1/6 : ℝ) < x ∧ MapClusterPt x throughPrimes f} := by
  have h : ∀ D, AxisPrime D → MapClusterPt (axisValue D) throughPrimes f :=
    fun D hD => axis_cluster hD (upperLower D hD)
  exact ⟨liminf_sixth lower (sixth_cluster h), infinite_values h⟩


/-- Integral estimates on the geometric quantities suffice. The additive
constant and starting prime may both depend on D. -/
def AxisBand (B : ℕ → ℕ) (D : ℕ) : Prop :=
  ∃ C N : ℕ, ∀ p ≥ N, p.Prime → SieveClass D p →
    (D+25)*p ≤ 6*D*B p ∧ 6*D*B p ≤ (D+25)*p + C

noncomputable def primeRatio (B : ℕ → ℕ) (p : ℕ) : ℝ := (B p : ℝ) / p

theorem estimate_of_band {B : ℕ → ℕ} {D : ℕ} (hD : AxisPrime D)
    (band : AxisBand B D) : AxisEstimate (primeRatio B) D := by
  obtain ⟨C,N,hN⟩ := band
  intro ε hε
  have hD0 : 0 < D := lt_trans (by decide : 0 < 300) hD.2.1
  have hDR : (0 : ℝ) < D := Nat.cast_pos.mpr hD0
  have hlim : Tendsto (fun p : ℕ => (C : ℝ) / (6*(D : ℝ)*p)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop)
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε))
  refine ⟨max N M, ?_⟩
  intro p hp hprime hc
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hprime.pos
  obtain ⟨hl,hu⟩ := hN p (by omega) hprime hc
  have hr : primeRatio B p - axisValue D =
      (6*(D : ℝ)*B p - (D+25 : ℝ)*p)/(6*(D : ℝ)*p) := by
    unfold primeRatio axisValue
    field_simp
  rw [hr, abs_of_nonneg (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hl)) (by positivity))]
  refine lt_of_le_of_lt ?_ (hM p (by omega))
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [sub_le_iff_le_add, add_comm (C : ℝ)]
  exact_mod_cast hu

theorem limits_of_bands {B : ℕ → ℕ}
    (lower : ∃ N : ℕ, ∀ p ≥ N, p.Prime → p ≤ 6*B p)
    (bands : ∀ D, AxisPrime D → AxisBand B D) :
    liminf (primeRatio B) throughPrimes = 1/6 ∧
    Set.Infinite {x | (1/6 : ℝ) < x ∧ MapClusterPt x throughPrimes (primeRatio B)} := by
  refine directional_limits ?_ (fun D hd => estimate_of_band hd (bands D hd))
  obtain ⟨N,hN⟩ := lower
  refine ⟨N, ?_⟩
  intro p hp hprime
  rw [primeRatio, div_le_div_iff₀ (by norm_num) (Nat.cast_pos.mpr hprime.pos), one_mul, mul_comm]
  exact_mod_cast hN p hp hprime

end GrossCrossings.Directional
