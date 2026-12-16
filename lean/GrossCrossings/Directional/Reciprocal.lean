import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Counting criteria for a Dirichlet series with coefficients in {0,1}.
The counting estimates are hypotheses. The set need not consist of primes.
We omit zero throughout, even when the supplied set contains zero.
-/

open Filter Finset
open scoped Classical
noncomputable section
namespace GrossCrossings.Directional.Reciprocal

def initial (S : Set ℕ) (X : ℕ) : Finset ℕ := (Icc 1 X).filter (· ∈ S)

def A (S : Set ℕ) (X : ℕ) : ℕ := (initial S X).card

def term (S : Set ℕ) (s : ℝ) (n : ℕ) : ℝ :=
  if 0 < n ∧ n ∈ S then 1/(n:ℝ)^s else 0

variable {S : Set ℕ} {s α C : ℝ}

theorem term_nonneg (S : Set ℕ) (s : ℝ) (n : ℕ) : 0 ≤ term S s n := by
  unfold term
  split <;> positivity

private theorem block (S : Set ℕ) (k : ℕ) :
    ∑ n ∈ Ico (2^k) (2^(k+1)), term S 1 n ≤ (A S (2^(k+1)):ℝ) / 2^k := by
  let T := (Ico (2^k) (2^(k+1)) : Finset ℕ).filter (fun n => 0 < n ∧ n ∈ S)
  have hc : T.card ≤ A S (2^(k+1)) := by
    apply card_le_card
    intro n hn
    obtain ⟨hn',hn₀,hs⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hn₀,(mem_Ico.mp hn').2.le⟩,hs⟩
  calc
    _ = ∑ n ∈ T, 1/(n:ℝ) := by simp only [T,sum_filter,term,Real.rpow_one]
    _ ≤ ∑ _n ∈ T, (1:ℝ)/2^k := by
      refine sum_le_sum fun n hn => one_div_le_one_div_of_le (by positivity) ?_
      exact_mod_cast (mem_Ico.mp (mem_filter.mp hn).1).1
    _ = (T.card:ℝ) / 2^k := by simp [div_eq_mul_inv]
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)

/-- No monotonicity of the indicator is required. -/
theorem dyadic (h : Summable (fun k : ℕ => (A S (2^(k+1)):ℝ)/2^k)) :
    Summable (term S 1) := by
  let f (k : ℕ) := (A S (2^(k+1)):ℝ)/2^k
  have hsum (k : ℕ) : ∑ n ∈ range (2^k), term S 1 n ≤ ∑ j ∈ range k, f j := by
    induction k with
    | zero => simp [term]
    | succ k ih =>
      have hm : (2:ℕ)^k ≤ 2^(k+1) := by rw [pow_succ]; omega
      rw [← sum_range_add_sum_Ico (term S 1) hm, sum_range_succ]
      exact add_le_add ih (block S k)
  refine summable_of_sum_range_le (c := ∑' k, f k) (term_nonneg S 1) ?_
  intro n
  have hs : range n ⊆ range (2^n) := range_mono Nat.lt_two_pow_self.le
  exact (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => term_nonneg S 1 i)).trans
    ((hsum n).trans (h.sum_le_tsum (range n) (fun _ _ => by positivity)))

/-- An eventual logarithmic saving of order two suffices, with any
constant and no restriction on the finite initial segment. -/
theorem logarithmic (h : ∀ᶠ X : ℕ in atTop, (A S X:ℝ) ≤ C*X/(Real.log X)^2) :
    Summable (term S 1) := by
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^(k+1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)).comp
      (tendsto_add_atTop_nat 1)
  let g (k : ℕ) := (2*C/(Real.log 2)^2)*(1/((k+1:ℕ):ℝ)^2)
  have hg : Summable g := by
    have hp : Summable (fun n : ℕ => (1:ℝ)/(n:ℝ)^2) :=
      Real.summable_one_div_nat_pow.mpr (by decide)
    exact ((summable_nat_add_iff 1).mpr hp).mul_left _
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually h)
  apply dyadic
  apply (summable_nat_add_iff N).mp
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
    ((summable_nat_add_iff N).mpr hg)
  intro n
  have hk := hN (n+N) (by omega)
  simp only [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at hk
  refine (div_le_div_of_nonneg_right hk (show (0:ℝ) ≤ 2^(n+N) by positivity)).trans ?_
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold g
  apply le_of_eq
  rw [pow_succ]
  field_simp

theorem reciprocal (h : ∀ᶠ X : ℕ in atTop, (A S X:ℝ) ≤ X/(Real.log X)^2) :
    Summable (term S 1) :=
  logarithmic (C := 1) (by simpa only [one_mul] using h)

/-- A convergent series bounds every normalized initial count. -/
theorem count_le (hs : 0 ≤ s) (h : Summable (term S s)) (X : ℕ) :
    (A S X:ℝ)/(X:ℝ)^s ≤ ∑' n, term S s n := by
  calc
    _ = ∑ _n ∈ initial S X, 1/(X:ℝ)^s := by simp [A,div_eq_mul_inv]
    _ ≤ ∑ n ∈ initial S X, term S s n := by
      refine sum_le_sum ?_
      intro n hn
      obtain ⟨hn',hmem⟩ := mem_filter.mp hn
      obtain ⟨hn₀,hnX⟩ := mem_Icc.mp hn'
      have hnpos : 0 < n := hn₀
      rw [term,if_pos ⟨hnpos,hmem⟩]
      exact one_div_le_one_div_of_le (by positivity)
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hnX) hs)
    _ ≤ _ := h.sum_le_tsum _ (fun n _ => term_nonneg S s n)

/-- Arbitrarily large initial counts of any strictly larger power suffice. -/
theorem diverges (hs : 0 ≤ s) (ha : s < α)
    (h : ∃ᶠ X : ℕ in atTop, (X:ℝ)^α ≤ (A S X:ℝ)) :
    ¬ Summable (term S s) := by
  intro hc
  have ht : Tendsto (fun X : ℕ => (X:ℝ)^(α-s)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr ha)).comp tendsto_natCast_atTop_atTop
  obtain ⟨X,hX,hpos,hlt⟩ :=
    (h.and_eventually ((eventually_gt_atTop 0).and
      (ht.eventually (eventually_gt_atTop (∑' n, term S s n))))).exists
  have h₀ : 0 < (X:ℝ) := by exact_mod_cast hpos
  rw [Real.rpow_sub h₀] at hlt
  exact (not_lt_of_ge ((div_le_div_of_nonneg_right hX (by positivity : 0 ≤ (X:ℝ)^s)).trans
    (count_le hs hc X))) hlt

/-- The lower estimates at nonnegative exponents alone also imply
divergence for every negative exponent, by comparison at zero. -/
theorem below_one
    (h : ∀ t : ℝ, 0 ≤ t → t < 1 →
      ∃ᶠ X : ℕ in atTop, (X:ℝ)^((1+t)/2) ≤ (A S X:ℝ))
    (hs : s < 1) : ¬ Summable (term S s) := by
  by_cases hs₀ : 0 ≤ s
  · exact diverges hs₀ (by linarith : s < (1+s)/2) (h s hs₀ hs)
  intro hc
  apply diverges (s := 0) le_rfl (by norm_num : (0:ℝ) < (1+0)/2)
    (h 0 le_rfl (by norm_num))
  refine Summable.of_nonneg_of_le (term_nonneg S 0) ?_ hc
  intro n
  unfold term
  split
  · next hn =>
      have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn.1)
      exact one_div_le_one_div_of_le (by have : 0 < n := hn.1; positivity)
        (Real.rpow_le_rpow_of_exponent_le hn' (le_of_not_ge hs₀))
  · exact le_rfl

/-- The two counting inputs give the exact convergence range on the
real line, including convergence at the endpoint. -/
theorem summable_iff
    (upper : ∀ᶠ X : ℕ in atTop, (A S X:ℝ) ≤ C*X/(Real.log X)^2)
    (lower : ∀ t : ℝ, 0 ≤ t → t < 1 →
      ∃ᶠ X : ℕ in atTop, (X:ℝ)^((1+t)/2) ≤ (A S X:ℝ)) :
    Summable (term S s) ↔ 1 ≤ s := by
  constructor
  · exact fun hc => le_of_not_gt fun hs => below_one lower hs hc
  intro hs
  refine Summable.of_nonneg_of_le (term_nonneg S s) ?_ (logarithmic upper)
  intro n
  unfold term
  split
  · next hn =>
      have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn.1)
      exact one_div_le_one_div_of_le (by have : 0 < n := hn.1; positivity)
        (Real.rpow_le_rpow_of_exponent_le hn' hs)
  · exact le_rfl

end GrossCrossings.Directional.Reciprocal
