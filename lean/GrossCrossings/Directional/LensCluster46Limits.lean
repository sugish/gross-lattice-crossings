import GrossCrossings.Directional.LensCluster46
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Cluster set of the arithmetic correction to the first threshold

The normalization is by the real logarithm, including both end points.
This does not assert a limit law for topological complexity.
-/

noncomputable section
namespace GrossCrossings.Directional.LensCluster46

open LensData46 LensOpt46 Filter Topology

variable {p n v l A : ℕ}

def correction (p A : ℕ) : ℝ := (A : ℝ) - (cut p A : ℝ) / ((p^2-1 : ℕ) : ℝ)

def ratio (p A : ℕ) : ℝ := correction p A / Real.logb (p : ℝ) (A : ℝ)

theorem log_bounds (hp : p.Prime) (hA : 1 ≤ A) :
    (Nat.log p A : ℝ) ≤ Real.logb (p : ℝ) (A : ℝ) ∧
    Real.logb (p : ℝ) (A : ℝ) < (Nat.log p A : ℝ) + 1 := by
  rw [← Real.natFloor_logb_natCast]
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  exact ⟨Nat.floor_le (Real.logb_nonneg hp' (Nat.one_le_cast.mpr hA)),
    Nat.lt_floor_add_one _⟩

theorem correction_bounds (hp : p.Prime) (hp3 : 3 ≤ p) (A : ℕ) :
    (e p (K p A) : ℝ) ≤ correction p A ∧
    correction p A ≤ (e p (K p A) : ℝ) + 1 := by
  have hw : p-1 < p^2-1 := by
    rw [pow_two]
    have := Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos
    omega
  have h0 : 0 < ((p^2-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < p^2-1 by omega)
  have h1 : ((p-1 : ℕ):ℝ) ≤ ((p^2-1 : ℕ):ℝ) := by exact_mod_cast hw.le
  have hK : (K p A : ℝ) + (e p (K p A) : ℝ) + (gamma p A : ℝ) = (A : ℝ) := by
    exact_mod_cast K_add_e_gamma hp A
  have hg : (gamma p A : ℝ) ≤ 1 := by exact_mod_cast gamma_le p A
  have hc : (cut p A : ℝ) = ((p^2-1 : ℕ):ℝ) * (K p A : ℝ) +
      ((p-1 : ℕ):ℝ) * (gamma p A : ℝ) := by rw [cut, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
  have hbot := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (gamma p A) (α := ℝ))
  have htop := mul_nonneg (Nat.cast_nonneg (p-1) (α := ℝ)) (Nat.cast_nonneg (gamma p A))
  unfold correction
  constructor
  · rw [le_sub_comm, div_le_iff₀ h0, hc, ← hK]
    linarith
  · rw [sub_le_comm, le_div_iff₀ h0, hc, ← hK]
    linarith [mul_le_mul_of_nonneg_left hg h0.le]

theorem correction_upper (hp : p.Prime) (hp3 : 3 ≤ p) (hA : 1 ≤ A) :
    0 ≤ correction p A ∧ correction p A ≤ Real.logb p A + 3 := by
  obtain ⟨hlo,hhi⟩ := correction_bounds hp hp3 A
  have hlt := lt_trans (K_lt p hA) (Nat.lt_pow_succ_log_self hp.one_lt A)
  have he := e_lt_pow hp hlt
  have he' : (e p (K p A) : ℝ) ≤ (Nat.log p A : ℝ) + 2 := by
    exact_mod_cast he
  exact ⟨(Nat.cast_nonneg _).trans hlo, by linarith [(log_bounds hp hA).1]⟩

private theorem rep_mono (p : ℕ) : Monotone (rep p) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [rep]
  exact Nat.le_add_right _ _

private theorem sq_le (hp3 : 3 ≤ p) (hn : 2 ≤ n) : n^2 ≤ p^n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num; nlinarith
  | succ i hi ih =>
    rw [pow_succ p]
    nlinarith [Nat.mul_le_mul_left (p^i) hp3]

/-- Number of low digits to be filled. The maximum handles the endpoint zero. -/
def width (x : ℝ) (n : ℕ) := max (n+1) ⌊x*(n:ℝ)^2⌋₊

def sample (p : ℕ) (x : ℝ) (n : ℕ) := expo p (n^2) (width x n)

private theorem width_bounds (hp3 : 3 ≤ p) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hn : 2 ≤ n) :
    width x n ≤ n^2 ∧ n^2 ≤ rep p (width x n) + width x n := by
  have h₁ : ⌊x*(n:ℝ)^2⌋₊ ≤ n^2 := by
    apply Nat.floor_le_of_le
    push_cast
    exact mul_le_of_le_one_left (by positivity) hx.2
  have h₂ : n+1 ≤ width x n := le_max_left _ _
  refine ⟨max_le (by nlinarith) h₁, ?_⟩
  have hs := rep_mono p h₂
  rw [rep] at hs
  have := sq_le hp3 hn
  omega

theorem sample_log (hp3 : 3 ≤ p) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hn : 2 ≤ n) : Nat.log p (sample p x n) = n^2 :=
  log_expo hp3 (width_bounds hp3 hx hn).1 (by nlinarith)

theorem sample_atTop (hp3 : 3 ≤ p) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (sample p x) atTop atTop := by
  apply tendsto_atTop_mono' _ _ tendsto_id
  filter_upwards [eventually_ge_atTop 2] with n hn
  have h := Nat.log_le_self p (sample p x n)
  rw [sample_log hp3 hx hn] at h
  change n ≤ _
  nlinarith

private theorem squeeze_ratio {x r y z : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hr : 2 ≤ r)
    (hz₁ : r^2 ≤ z) (hz₂ : z < r^2+1)
    (hy₁ : x*r^2 ≤ y) (hy₂ : y ≤ x*r^2+r+3) :
    x-4/r ≤ y/z ∧ y/z ≤ x+4/r := by
  have hr' : 0 < r := by linarith
  have hz' : 0 < z := by nlinarith
  have hδ : 4*r ≤ (4/r)*z := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hr']
    nlinarith
  have hx₁ := mul_le_mul_of_nonneg_left hz₂.le hx.1
  have hx₂ := mul_le_mul_of_nonneg_left hz₁ hx.1
  rw [le_div_iff₀ hz', div_le_iff₀ hz']
  constructor <;> linarith [hx.2]

theorem sample_bounds (hp : p.Prime) (hp3 : 3 ≤ p)
    {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hn : 2 ≤ n) :
    x - 4/(n:ℝ) ≤ ratio p (sample p x n) ∧ ratio p (sample p x n) ≤ x + 4/(n:ℝ) := by
  have hw := width_bounds hp3 hx hn
  have hA : 1 ≤ sample p x n := by unfold sample expo; omega
  obtain ⟨hl,hu⟩ := log_bounds hp hA
  rw [sample_log hp3 hx hn, Nat.cast_pow] at hl hu
  obtain ⟨hL,hU⟩ := correction_bounds hp hp3 (sample p x n)
  unfold sample at hL hU
  rw [K_peak hp hw.1 hw.2, e_peak hp hw.1, Nat.cast_add, Nat.cast_one] at hL hU
  apply squeeze_ratio hx (by exact_mod_cast hn) hl hu
  · have hw' : (⌊x*(n:ℝ)^2⌋₊:ℝ) ≤ (width x n : ℝ) := by
      exact_mod_cast (show ⌊x*(n:ℝ)^2⌋₊ ≤ width x n from le_max_right _ _)
    unfold sample
    linarith [Nat.lt_floor_add_one (x*(n:ℝ)^2)]
  · have hw' : (width x n : ℝ) ≤ x*(n:ℝ)^2 + n + 1 := by
      have h₀ : 0 ≤ x*(n:ℝ)^2 := mul_nonneg hx.1 (sq_nonneg _)
      rw [width, Nat.cast_max, Nat.cast_add, Nat.cast_one]
      exact max_le (by linarith) (by linarith [Nat.floor_le h₀, Nat.cast_nonneg (α := ℝ) n])
    unfold sample
    linarith

theorem sample_limit (hp : p.Prime) (hp3 : 3 ≤ p)
    {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun n => ratio p (sample p x n)) atTop (𝓝 x) := by
  have hδ : Tendsto (fun n : ℕ => (4:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hx' : Tendsto (fun _ : ℕ => x) atTop (𝓝 x) := tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hx'.sub hδ)
    (by simpa using hx'.add hδ) ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn using (sample_bounds hp hp3 hx hn).1
  · filter_upwards [eventually_ge_atTop 2] with n hn using (sample_bounds hp hp3 hx hn).2

/-- Exact set of subsequential limits, for the optimized obstruction. -/
theorem cluster (hp : p.Prime) (hp3 : 3 ≤ p) (x : ℝ) :
    (∃ a : ℕ → ℕ, Tendsto a atTop atTop ∧
      Tendsto (fun n => ratio p (a n)) atTop (𝓝 x)) ↔ x ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · rintro ⟨a,ha,hx⟩
    have hp' : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    have hl : Tendsto (fun n => Real.logb p (a n)) atTop atTop :=
      (Real.tendsto_logb_atTop hp').comp (tendsto_natCast_atTop_atTop.comp ha)
    have hδ : Tendsto (fun n => 3 / Real.logb p (a n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hl
    constructor
    · apply ge_of_tendsto hx
      filter_upwards [ha.eventually (eventually_ge_atTop 1), hl.eventually (eventually_gt_atTop 0)]
        with n hn h using div_nonneg (correction_upper hp hp3 hn).1 h.le
    · have hh : Tendsto (fun n => 1 + 3 / Real.logb p (a n)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1:ℝ))).add hδ
      apply le_of_tendsto_of_tendsto hx hh
      filter_upwards [ha.eventually (eventually_ge_atTop 1), hl.eventually (eventually_gt_atTop 0)]
        with n hn h
      have hb := div_le_div_of_nonneg_right (correction_upper hp hp3 hn).2 h.le
      rw [add_div, div_self h.ne'] at hb
      exact hb
  · intro hx
    exact ⟨sample p x, sample_atTop hp3 hx, sample_limit hp hp3 hx⟩

#print axioms sample_limit
#print axioms cluster

end GrossCrossings.Directional.LensCluster46
