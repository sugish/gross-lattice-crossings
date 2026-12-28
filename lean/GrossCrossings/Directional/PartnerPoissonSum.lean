import GrossCrossings.Directional.PartnerPoissonShell
import GrossCrossings.Directional.PartnerDecayCount

/-!
# Combining the partner shells

We recover the full squared grid norm in (3) of short-partners-v21.md
with the explicit finite divisor factor from PartnerFibre. The test
constant depends only on ψ. T may be any integer at least b/δ.
-/

noncomputable section
namespace GrossCrossings.Directional.PartnerPoisson

open Filter Finset MeasureTheory PartnerFibre PartnerShell PartnerDecay
open scoped Topology ContDiff

/-- Triangle inequality, squared, for the normalized grid norm. -/
theorem grid_triangle (D : ℕ) [NeZero D] (K : Finset ℕ) (f : ℕ → ZMod D → ℂ) :
    (∑ j : ZMod D, ‖∑ k ∈ K, f k j‖ ^ 2) / (D : ℝ) ≤
      (∑ k ∈ K, Real.sqrt ((∑ j : ZMod D, ‖f k j‖ ^ 2) / (D : ℝ))) ^ 2 := by
  have hs : (∑ k ∈ K, Real.sqrt ((∑ j : ZMod D, ‖f k j‖ ^ 2) / (D : ℝ))) =
      (∑ k ∈ K, Real.sqrt (∑ j : ZMod D, ‖f k j‖ ^ 2)) / Real.sqrt D := by
    rw [sum_div]
    exact sum_congr rfl fun _ _ => Real.sqrt_div (sum_nonneg fun _ _ => sq_nonneg _) _
  rw [hs, div_pow, Real.sq_sqrt (Nat.cast_nonneg D)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg D)
  refine (sum_le_sum fun j _ =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le K (fun k => f k j)) 2).trans ?_
  simp only [pow_two, sum_mul_sum]
  rw [sum_comm]
  refine sum_le_sum ?_
  intro k _
  rw [sum_comm]
  refine sum_le_sum ?_
  intro l _
  simpa only [pow_two] using
    Real.sum_mul_le_sqrt_mul_sqrt univ (fun j => ‖f k j‖) (fun j => ‖f l j‖)

/-- Exhaust the actual grid by pairwise disjoint finite bands. -/
theorem combine {D : ℕ} [NeZero D] (S : Finset ℕ) {b : ℕ} {δ : ℝ} {ψ : ℝ → ℝ}
    (hc : HasCompactSupport ψ) (hψ : ContDiff ℝ ∞ ψ) (hb : 0 < b) (hδ : 0 < δ)
    (m : ℕ → ℕ) (L : ℕ → Finset ℤ) (hp : Pairwise (fun k l => Disjoint (L k) (L l)))
    (hcover : ∀ t : ℤ, ∃ k, t ∈ L k)
    (hs : Summable fun k => Real.sqrt (energy D S (L k) b δ ψ m))
    {A : ℝ} (ha : (∑' k, Real.sqrt (energy D S (L k) b δ ψ m)) ≤ A) :
    (∑ j : ZMod D, (sample S b δ ψ m j - mainTerm S D b δ ψ m) ^ 2) / (D : ℝ) ≤ A ^ 2 := by
  let U := fun n => (range n).biUnion L
  have hu : Tendsto U atTop atTop := by
    refine tendsto_atTop.mpr ?_
    intro F
    change ∀ᶠ n in atTop, ∀ t ∈ F, t ∈ U n
    apply (eventually_all_finset F).mpr
    intro t _
    obtain ⟨k,hk⟩ := hcover t
    filter_upwards [eventually_gt_atTop k] with n hn
    exact mem_biUnion.mpr ⟨k, mem_range.mpr hn, hk⟩
  apply energy_le S hc hψ hb hδ m D hu
  refine Eventually.of_forall ?_
  intro n
  have hid (j : ZMod D) : shell S (U n) b δ ψ m j =
      ∑ k ∈ range n, shell S (L k) b δ ψ m j := by
    have hp' : (↑(range n) : Set ℕ).PairwiseDisjoint L :=
      fun _ _ _ _ h => hp h
    simp only [shell_eq, U, sum_biUnion hp']
  simp_rw [hid]
  refine (grid_triangle D (range n) (fun k j => shell S (L k) b δ ψ m j)).trans ?_
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => Real.sqrt_nonneg _)
    ((hs.sum_le_tsum (range n) (fun _ _ => Real.sqrt_nonneg _)).trans ha) 2

/-- The least k with |t| ≤ 2^k T assigns each frequency to exactly
one band, with the lower edge needed in the Schwartz estimate. -/
theorem bands {δ : ℝ} (hδ : 0 < δ) {b T : ℕ} (hb : 0 < b) (hT : (b : ℝ) ≤ δ * T) :
    ∃ L : ℕ → Finset ℤ, Pairwise (fun k l => Disjoint (L k) (L l)) ∧
      (∀ t : ℤ, ∃ k, t ∈ L k) ∧ (∀ k, ∀ t ∈ L k, t.natAbs ≤ 2^k*T) ∧
      (∀ k, ∀ t ∈ L k, t ≠ 0 → (2 : ℝ)^k ≤ 2 * (1 + |δ*t/b|)) := by
  have hb' : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  have ht : 0 < T := by
    by_contra! he
    rw [show T = 0 by omega, Nat.cast_zero, mul_zero] at hT
    exact hb'.not_ge hT
  have hex (t : ℤ) : ∃ k : ℕ, t.natAbs ≤ 2^k*T := by
    refine ⟨t.natAbs, (Nat.lt_two_pow_self).le.trans ?_⟩
    exact Nat.le_mul_of_pos_right _ ht
  let idx (t : ℤ) := Nat.find (hex t)
  let L (k : ℕ) := (Icc (-((2^k*T : ℕ) : ℤ)) ((2^k*T : ℕ) : ℤ)).filter
    (fun t => idx t = k)
  have mem (t : ℤ) (k : ℕ) : t ∈ L k ↔ idx t = k := by
    refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_,h⟩⟩
    have hh : t.natAbs ≤ 2^k*T := h ▸ Nat.find_spec (hex t)
    exact mem_Icc.mpr (by omega)
  refine ⟨L, ?_, fun t => ⟨idx t, (mem t _).mpr rfl⟩, ?_, ?_⟩
  · intro k l h
    exact disjoint_left.mpr fun t hk hl =>
      h (((mem t k).mp hk).symm.trans ((mem t l).mp hl))
  · intro k t hk
    rw [← (mem t k).mp hk]
    exact Nat.find_spec (hex t)
  · intro k t hk _
    cases k with
    | zero =>
      rw [pow_zero]
      linarith only [abs_nonneg (δ*(t : ℝ)/b)]
    | succ k =>
      have hlt : k < Nat.find (hex t) := by
        change k < idx t
        rw [(mem t _).mp hk]
        exact Nat.lt_succ_self _
      have hs : 2^k*T < t.natAbs := lt_of_not_ge (Nat.find_min (hex t) hlt)
      have hx : (2 : ℝ)^k * T ≤ |(t : ℝ)| := by
        have hy : (2 : ℝ)^k * T ≤ (t.natAbs : ℝ) := by exact_mod_cast hs.le
        simpa using hy
      have hl : (2 : ℝ)^k ≤ |δ*t/b| := by
        rw [abs_div, abs_mul, abs_of_pos hδ, abs_of_pos hb', le_div_iff₀ hb']
        calc
          _ ≤ (2 : ℝ)^k * (δ * T) := mul_le_mul_of_nonneg_left hT (by positivity)
          _ = δ * ((2 : ℝ)^k * T) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hx hδ.le
      rw [pow_succ]
      linarith only [hl]

/-- The explicit divisor-count form of the partner variance estimate. -/
theorem partner_estimate {ψ : ℝ → ℝ} (hc : HasCompactSupport ψ) (hψ : ContDiff ℝ ∞ ψ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : ℕ} [NeZero D] (S : Finset ℕ) (b : ℕ)
      (δ : ℝ) (m : ℕ → ℕ) (T B : ℕ), 1 < D → 0 < b → 0 < δ → (b : ℝ) ≤ δ * T →
      (∀ E ∈ S, ((E : ℤ)-D).natAbs ≤ B) →
      (∑ j : ZMod D, (sample S b δ ψ m j - mainTerm S D b δ ψ m) ^ 2) / (D : ℝ) ≤
        4 * ((bound D T B * (2*T) : ℕ) : ℝ) *
          ((δ/b)^2 * C^2 * ∑ E ∈ S with b ∣ E, (m E : ℝ)^2) := by
  obtain ⟨C,hC,H⟩ := series_count hc hψ
  refine ⟨C,hC,?_⟩
  intro D _ S b δ m T B hd hb hδ hT he
  obtain ⟨L,hp,hcover,ht,hband⟩ := bands hδ hb hT
  obtain ⟨hs,ha⟩ := H S L b δ m T B hd ht he hband
  refine (combine S hc hψ hb hδ m L hp hcover hs ha).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  ring

end GrossCrossings.Directional.PartnerPoisson
