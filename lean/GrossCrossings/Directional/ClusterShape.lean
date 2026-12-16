import GrossCrossings.Directional.LimitPoints
import GrossCrossings.Directional.SlopeCutoff
import Mathlib.Topology.DiscreteSubset

/-! Shape of the set of prime-subsequence limits.
The uniform approximation hypothesis applies only above a fixed cutoff.
It does not require one modulus or one error term for all cutoffs. -/

open Filter Topology
namespace GrossCrossings.Directional

/-- Prime subsequences, excluding all finite exceptions. -/
def primeSpectrum (f : ℕ → ℝ) : Set ℝ :=
  {x | MapClusterPt x throughPrimes f}

def CutoffApprox (A : ℝ → Prop) (f : ℕ → ℝ) : Prop :=
  ∀ t : ℝ, 1/6 < t → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ p in throughPrimes, t ≤ f p → ∃ s, A s ∧ |f p-s| < ε

variable {f : ℕ → ℝ} {x : ℝ} {A : ℝ → Prop}

theorem cluster_above_cutoff
    (finite : ∀ ε : ℝ, 0 < ε → Set.Finite {s | 1/6 + ε ≤ s ∧ A s})
    (approx : CutoffApprox A f) (hx : x ∈ primeSpectrum f) (h : 1/6 < x) : A x := by
  let δ : ℝ := (x-1/6)/4
  have hδ : 0 < δ := by unfold δ; linarith
  have hsplit : x = 1/6 + 4*δ := by unfold δ; ring
  let S := {s | 1/6 + δ ≤ s ∧ A s}
  have hs : IsClosed S := (finite δ hδ).isClosed
  suffices x ∈ closure S by
    rw [hs.closure_eq] at this
    exact this.2
  refine Metric.mem_closure_iff.mpr ?_
  intro ε hε
  let η := min δ (ε/2)
  have hη : 0 < η := lt_min hδ (by linarith)
  have hd : η ≤ δ := min_le_left _ _
  have he : η ≤ ε/2 := min_le_right _ _
  have near := mapClusterPt_iff_frequently.mp hx _ (Metric.ball_mem_nhds x hη)
  have eventually := approx (1/6+δ) (by linarith) η hη
  obtain ⟨p, hp, hs'⟩ := (near.and_eventually eventually).exists
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hp
  obtain ⟨s,ha,hb⟩ := hs' (by linarith)
  rw [abs_lt] at hb
  refine ⟨s, ⟨by linarith,ha⟩, ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem finite_tail
    (finite : ∀ ε : ℝ, 0 < ε → Set.Finite {s | 1/6 + ε ≤ s ∧ A s})
    (approx : CutoffApprox A f) {t : ℝ} (ht : 1/6 < t) :
    Set.Finite (primeSpectrum f ∩ Set.Ici t) := by
  refine (finite (t-1/6) (by linarith)).subset ?_
  intro x hx
  have htx : t ≤ x := hx.2
  exact ⟨by linarith, cluster_above_cutoff finite approx hx.1 (ht.trans_le htx)⟩

theorem spectrum_lower
    (lower : ∃ N : ℕ, ∀ p ≥ N, p.Prime → (1/6 : ℝ) ≤ f p)
    (hx : x ∈ primeSpectrum f) : 1/6 ≤ x := by
  obtain ⟨N,hN⟩ := lower
  have hge : ∀ᶠ p in throughPrimes, (1/6 : ℝ) ≤ f p := by
    rw [throughPrimes, eventually_inf_principal, eventually_atTop]
    exact ⟨N,hN⟩
  by_contra! h
  have near := mapClusterPt_iff_frequently.mp hx _ (Iio_mem_nhds h)
  obtain ⟨_,hlt,hge'⟩ := (near.and_eventually hge).exists
  exact (not_lt_of_ge hge') hlt

/-- Finiteness of each upper tail is enough, regardless of how it was proved. -/
theorem one_accumulation_point
    (lower : ∃ N : ℕ, ∀ p ≥ N, p.Prime → (1/6 : ℝ) ≤ f p)
    (many : Set.Infinite {x | (1/6 : ℝ) < x ∧ MapClusterPt x throughPrimes f})
    (tail : ∀ t : ℝ, 1/6 < t → Set.Finite (primeSpectrum f ∩ Set.Ici t)) :
    AccPt x (𝓟 (primeSpectrum f)) ↔ x = 1/6 := by
  constructor
  · intro hx
    rcases lt_trichotomy x (1/6 : ℝ) with hl | he | hg
    · obtain ⟨v,⟨hv,hv'⟩,_⟩ := accPt_iff_nhds.mp hx _ (Iio_mem_nhds hl)
      exact (not_lt_of_ge (spectrum_lower lower hv') hv).elim
    · exact he
    · obtain ⟨t,ht,hx'⟩ := exists_between hg
      have hy : AccPt x (𝓟 (primeSpectrum f ∩ Set.Ici t)) := by
        refine accPt_iff_nhds.mpr ?_
        intro U hu
        obtain ⟨v,⟨⟨hU,htv⟩,hv⟩,hne⟩ := accPt_iff_nhds.mp hx _
          (inter_mem hu (Ioi_mem_nhds hx'))
        exact ⟨v, ⟨hU, hv, Set.mem_Ici.mpr (le_of_lt (Set.mem_Ioi.mp htv))⟩, hne⟩
      exact (Set.Infinite.of_accPt hy (tail t ht)).elim
  · rintro rfl
    refine accPt_iff_nhds.mpr ?_
    intro U hu
    obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp hu
    obtain ⟨v,⟨hv,hv'⟩,ho⟩ := many.exists_notMem_finite (tail (1/6+ε) (by linarith))
    have he : v < 1/6+ε := lt_of_not_ge (fun h => ho ⟨hv',h⟩)
    refine ⟨v, ⟨hs ?_,hv'⟩, ne_of_gt hv⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith

theorem countable_spectrum
    (lower : ∃ N : ℕ, ∀ p ≥ N, p.Prime → (1/6 : ℝ) ≤ f p)
    (tail : ∀ t : ℝ, 1/6 < t → Set.Finite (primeSpectrum f ∩ Set.Ici t)) :
    (primeSpectrum f).Countable := by
  let S := fun n : ℕ => primeSpectrum f ∩ Set.Ici (1/6 + 1/((n:ℝ)+1))
  have hc : Set.Countable (⋃ n : ℕ, S n) :=
    Set.countable_iUnion fun n => (tail _ (lt_add_of_pos_right _ (by positivity))).countable
  refine (hc.insert (1/6)).mono ?_
  intro x hx
  rcases (spectrum_lower lower hx).eq_or_lt with h|h
  · exact Or.inl h.symm
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
  exact Or.inr (Set.mem_iUnion.mpr ⟨n,hx,by change 1/6 + 1/((n:ℝ)+1) ≤ x; linarith⟩)


/-- The entrance norm is either small or in an integral band about a
reduced-block slope. The condition is imposed only for sufficiently large
primes. A slope need not be attached to any prime outside that range. -/
def EntranceBand (p H : ℤ) : Prop :=
  ∃ d : ℤ, 0 < d ∧ 27*d^3 ≤ 256*p^2 ∧
    (H ≤ d ∨ ∃ k b W j : ℤ, SlopeData d k b W j ∧
      4*p*j ≤ d*H ∧ d*H ≤ 4*p*j+2*d^2)

def SlopeApprox (f : ℕ → ℝ) : Prop := CutoffApprox AxisSlope f

/-- A uniform bound d/p ≤ 1/M, valid even if the shortest axis changes. -/
private theorem band_dilution {p d M : ℤ}
    (hp : 0 < p) (hM : 0 < M)
    (hv : 27*d^3 ≤ 256*p^2) (hsize : 10*M^3 ≤ p) : M*d ≤ p := by
  by_contra! hb
  have hd := hp.le.trans hb.le
  have h₂ := mul_le_mul hb.le hb.le hp.le hd
  have h₃ := mul_le_mul h₂ hb.le hp.le (mul_nonneg hd hd)
  linarith only [h₃, mul_le_mul_of_nonneg_left hv (pow_nonneg hM.le 3),
    mul_le_mul_of_nonneg_right hsize (sq_nonneg p), mul_pos (mul_pos hp hp) hp]

theorem approximate_bands {B : ℕ → ℕ}
    (bands : ∃ N : ℕ, ∀ p ≥ N, p.Prime → EntranceBand p (B p)) :
    SlopeApprox (primeRatio B) := by
  obtain ⟨N,hN⟩ := bands
  intro t ht ε hε
  obtain ⟨M,hM⟩ := exists_nat_gt (max (6:ℝ) (2/ε))
  have hm : 6 < M := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hM)
  have hmε : 2 < (M:ℝ)*ε := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hM)
  rw [throughPrimes, eventually_inf_principal, eventually_atTop]
  refine ⟨max N (10*M^3), ?_⟩
  intro p hp hprime ht'
  have hp' : p.Prime := hprime
  have hpR : (0:ℝ) < p := Nat.cast_pos.mpr hp'.pos
  obtain ⟨d,hd,hv,hw⟩ := hN p (by omega) hp'
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hs : 10*(M:ℤ)^3 ≤ p := by exact_mod_cast (show 10*M^3 ≤ p by omega)
  have hc := band_dilution (show (0:ℤ) < p by exact_mod_cast hp'.pos) (by omega) hv hs
  have hcR : (M:ℝ)*d ≤ p := by exact_mod_cast hc
  rcases hw with h | ⟨k,b,W,j,a,hl,hu⟩
  · have small : primeRatio B p ≤ 1/6 := by
      rw [primeRatio, div_le_div_iff₀ hpR (by norm_num), one_mul]
      have h' : (B p : ℝ) ≤ d := by exact_mod_cast h
      have h6 : (6:ℝ) < M := by exact_mod_cast hm
      linarith only [h', hcR, mul_lt_mul_of_pos_right h6 hdR]
    exact (not_lt_of_ge small (ht.trans_le ht')).elim
  · refine ⟨4*(j:ℝ)/d, ⟨d,k,b,W,j,a,rfl⟩, ?_⟩
    have lo : 4*(p:ℝ)*j ≤ d*(B p:ℝ) := by exact_mod_cast hl
    have hi : (d:ℝ)*B p ≤ 4*(p:ℝ)*j+2*(d:ℝ)^2 := by exact_mod_cast hu
    have he : 2*(d:ℝ)^2 < ε*((p:ℝ)*d) := by
      linarith only [mul_lt_mul_of_pos_right hmε (sq_pos_of_pos hdR),
        mul_le_mul_of_nonneg_right hcR (mul_pos hε hdR).le]
    rw [primeRatio, div_sub_div _ _ hpR.ne' hdR.ne', abs_of_nonneg
      (div_nonneg (by linarith only [lo]) (mul_pos hpR hdR).le), div_lt_iff₀ (mul_pos hpR hdR)]
    linarith only [hi,he]

/-- All cluster values strictly above 1/6 are reduced-block slopes. -/
theorem spectrum_slope (approx : SlopeApprox f)
    (hx : x ∈ primeSpectrum f) (h : 1/6 < x) : AxisSlope x :=
  cluster_above_cutoff (fun _ hε => slope_finite hε) approx hx h

theorem spectrum_tail (approx : SlopeApprox f) {t : ℝ} (ht : 1/6 < t) :
    Set.Finite (primeSpectrum f ∩ Set.Ici t) :=
  finite_tail (fun _ hε => slope_finite hε) approx ht

/-- The finite candidate property and an eventual lower bound suffice,
once infinitely many cluster points above 1/6 have been established. -/
theorem spectrum_shape (approx : SlopeApprox f)
    (lower : ∃ N : ℕ, ∀ p ≥ N, p.Prime → (1/6 : ℝ) ≤ f p)
    (many : Set.Infinite {x | (1/6 : ℝ) < x ∧ MapClusterPt x throughPrimes f}) :
    (primeSpectrum f).Countable ∧
    (∀ x : ℝ, AccPt x (𝓟 (primeSpectrum f)) ↔ x = 1/6) :=
  ⟨countable_spectrum lower (fun _ ht => spectrum_tail approx ht),
    fun _ => one_accumulation_point lower many (fun _ ht => spectrum_tail approx ht)⟩

end GrossCrossings.Directional
