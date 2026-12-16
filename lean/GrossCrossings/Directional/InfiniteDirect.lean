import GrossCrossings.Directional.IsometricCounts
import GrossCrossings.Directional.SlopeConnection

/-!
# The upper part of the prime spectrum without class-number input

On each fixed progression the explicit six-axis pair forces p < 6B.
Thus one only needs the geometric description of a maximizing direction
in this strict range. No supply of planes, lower bound away from these
progressions, or prior size estimate on B is used. This gives the upper
inequality for the liminf. The reverse inequality remains separate.
-/

open Filter Topology
namespace GrossCrossings.Directional

variable {p H D N : ℕ} {B : ℕ → ℕ}

/-- On the selected progression the explicit pair itself crosses the
threshold needed to invoke the geometric upper bound. -/
theorem progression_value_direct [hp : Fact p.Prime] (hD : AxisPrime D)
    (hc : SieveClass D p) (hsize : 10*D^3 ≤ p) (cover : WeakCovers p H)
    (refineAbove : p < 6*H → RefinedExtremal p H) :
    p < 6*H ∧ 6*D*H = (D+25)*p+150 := by
  have hl := via_six hp.out hD hc hsize (cover.covers hp.out.pos)
  have hstrict : p < 6*H := by
    by_contra! h
    nlinarith only [hl,mul_le_mul_of_nonneg_left h (Nat.zero_le D),Nat.zero_le p]
  exact ⟨hstrict, le_antisymm
    (via_extremal hD hc hsize (refineAbove hstrict).extremal) hl⟩

/-- Each specified value is attained as a subsequential limit, even if
B has no known pointwise lower bound at arbitrary primes. -/
theorem axis_cluster_direct
    (geometry : ∀ p ≥ N, ∀ [Fact p.Prime], WeakCovers p (B p) ∧
      (p < 6*B p → RefinedExtremal p (B p))) (hD : AxisPrime D) :
    axisValue D ∈ primeSpectrum (primeRatio B) := by
  apply axis_cluster hD
  apply estimate_of_band hD
  refine ⟨150,max N (10*D^3),?_⟩
  intro p hp hp' hc
  let : Fact p.Prime := ⟨hp'⟩
  obtain ⟨cover,ext⟩ := geometry p (by omega)
  have he := (progression_value_direct hD hc (by omega) cover ext).2
  omega

/-- The point 1/6 belongs to the spectrum and is itself approached by
infinitely many distinct spectrum values from above. -/
theorem limits_direct
    (geometry : ∀ p ≥ N, ∀ [Fact p.Prime], WeakCovers p (B p) ∧
      (p < 6*B p → RefinedExtremal p (B p))) :
    liminf (primeRatio B) throughPrimes ≤ 1/6 ∧
    (1/6 : ℝ) ∈ primeSpectrum (primeRatio B) ∧
    Set.Infinite {x | (1/6 : ℝ) < x ∧ MapClusterPt x throughPrimes (primeRatio B)} ∧
    AccPt (1/6 : ℝ) (𝓟 (primeSpectrum (primeRatio B) ∩ Set.Ioi (1/6))) := by
  have axes : ∀ D, AxisPrime D → MapClusterPt (axisValue D) throughPrimes (primeRatio B) :=
    fun _ hd => axis_cluster_direct geometry hd
  have hs := sixth_cluster axes
  have hnn : ∀ᶠ p in throughPrimes, (0:ℝ) ≤ primeRatio B p :=
    Eventually.of_forall fun p => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  refine ⟨hs.liminf_le (isBoundedUnder_of_eventually_ge hnn),hs,infinite_values axes,?_⟩
  apply accPt_iff_nhds.mpr
  intro U hu
  obtain ⟨D,hd,hU⟩ := (axis_frequently.and_eventually (value_limit.eventually hu)).exists
  have hpos : (0:ℝ) < D := Nat.cast_pos.mpr (lt_trans (by decide : 0 < 300) hd.2.1)
  have hgt : 1/6 < axisValue D := lt_add_of_pos_right _ (by positivity)
  exact ⟨axisValue D,⟨hU,axes D hd,hgt⟩,hgt.ne'⟩

/-- Below the threshold replace B by zero. This preserves all tests at
t > 1/6 and makes the entrance-band hypothesis true everywhere. -/
theorem slope_approx_direct
    (refineAbove : ∀ p ≥ N, ∀ [Fact p.Prime], p < 6*B p → RefinedExtremal p (B p)) :
    SlopeApprox (primeRatio B) := by
  let C := fun p => if p < 6*B p then B p else 0
  have approx : SlopeApprox (primeRatio C) := by
    apply approximate_bands
    refine ⟨N,?_⟩
    intro p hp hp'
    let : Fact p.Prime := ⟨hp'⟩
    unfold C
    split
    · next h => exact (refineAbove p hp h).band h.le
    · have hpos : (1:ℤ) ≤ p := by exact_mod_cast hp'.one_lt.le
      refine ⟨1,by decide,?_,Or.inl (by norm_num)⟩
      nlinarith only [hpos]
  intro t ht ε hε
  filter_upwards [approx t ht ε hε] with p h hp
  have habove : p < 6*B p := by
    have hr := ht.trans_le hp
    rw [primeRatio] at hr
    by_cases hz : p = 0
    · rw [hz] at hr
      norm_num at hr
    have hp' : (0:ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
    have hh : (p:ℝ) < 6*B p := by linarith only [(lt_div_iff₀ hp').mp hr]
    exact_mod_cast hh
  have he : primeRatio C p = primeRatio B p := by simp [primeRatio,C,habove]
  rw [he] at h
  exact h hp

/-- Above 1/6 the spectrum is countably infinite and locally finite.
Its only accumulation point is 1/6. This assertion concerns the upper
part of the spectrum only and makes no claim that the lower part is empty. -/
theorem shape_direct
    (geometry : ∀ p ≥ N, ∀ [Fact p.Prime], WeakCovers p (B p) ∧
      (p ≤ 6*B p → RefinedExtremal p (B p))) :
    liminf (primeRatio B) throughPrimes ≤ 1/6 ∧
    (1/6 : ℝ) ∈ primeSpectrum (primeRatio B) ∧
    (primeSpectrum (primeRatio B) ∩ Set.Ioi (1/6)).Infinite ∧
    (primeSpectrum (primeRatio B) ∩ Set.Ioi (1/6)).Countable ∧
    (∀ t : ℝ, 1/6 < t → Set.Finite (primeSpectrum (primeRatio B) ∩ Set.Ici t)) ∧
    (∀ x : ℝ, 1/6 < x → x ∈ primeSpectrum (primeRatio B) → AxisSlope x) ∧
    (∀ x : ℝ, AccPt x (𝓟 (primeSpectrum (primeRatio B) ∩ Set.Ioi (1/6))) ↔ x = 1/6) := by
  have h : ∀ p ≥ N, ∀ [Fact p.Prime], WeakCovers p (B p) ∧
      (p < 6*B p → RefinedExtremal p (B p)) :=
    fun p hp _ => ⟨(geometry p hp).1,fun e => (geometry p hp).2 e.le⟩
  obtain ⟨hl,hs,many,acc⟩ := limits_direct h
  have approx := slope_approx_direct (B:=B) (N:=N) (fun p hp _ => (h p hp).2)
  have tail := fun t (ht : 1/6 < t) => spectrum_tail approx ht
  refine ⟨hl,hs,many.mono (fun _ e => ⟨e.2,e.1⟩),?_,tail,
    fun _ hx hc => spectrum_slope approx hc hx,?_⟩
  · let S := fun n : ℕ => primeSpectrum (primeRatio B) ∩ Set.Ici (1/6 + 1/((n:ℝ)+1))
    have hc : Set.Countable (⋃ n : ℕ, S n) :=
      Set.countable_iUnion fun n => (tail _ (lt_add_of_pos_right _ (by positivity))).countable
    apply hc.mono
    rintro x ⟨hx,hx'⟩
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (Set.mem_Ioi.mp hx'))
    exact Set.mem_iUnion.mpr ⟨n,hx,by change 1/6 + 1/((n:ℝ)+1) ≤ x; linarith⟩
  · intro x
    refine ⟨fun hx => ?_,fun he => he.symm ▸ acc⟩
    rcases lt_trichotomy x (1/6:ℝ) with hlo|he|hhi
    · obtain ⟨v,⟨hv,_,hv'⟩,_⟩ := accPt_iff_nhds.mp hx _ (Iio_mem_nhds hlo)
      exact (not_lt.mpr (Set.mem_Ioi.mp hv').le (Set.mem_Iio.mp hv)).elim
    · exact he
    obtain ⟨t,ht,ht'⟩ := exists_between hhi
    have hy : AccPt x (𝓟 (primeSpectrum (primeRatio B) ∩ Set.Ici t)) := by
      apply accPt_iff_nhds.mpr
      intro U hu
      obtain ⟨v,⟨⟨hv,hv'⟩,hc,_⟩,hne⟩ := accPt_iff_nhds.mp hx _
        (inter_mem hu (Ioi_mem_nhds ht'))
      exact ⟨v,⟨hv,hc,Set.mem_Ici.mpr (Set.mem_Ioi.mp hv').le⟩,hne⟩
    exact (Set.Infinite.of_accPt hy (tail t ht)).elim

end GrossCrossings.Directional
