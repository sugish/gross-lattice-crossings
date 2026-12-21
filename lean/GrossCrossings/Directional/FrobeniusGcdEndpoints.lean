import GrossCrossings.Directional.FrobeniusTailLower
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Exact divisor endpoints of the inclusive gcd tail

For each nonempty tail, raising the threshold to the first surviving
divisor preserves the count. Inserting zero also covers q = 1 and q = 2.
See `paper/directional/pairs/frobenius-endpoints.md`.
-/

open Finset
open GrossCrossings.Directional.FrobeniusWitness
open GrossCrossings.Directional.FrobeniusTailLower

namespace GrossCrossings.Directional.FrobeniusGcdEndpoints

noncomputable section

variable {q d : ℕ} {u : ℝ}

theorem one_le_log_nat_iff (d : ℕ) : 1 ≤ Real.log d ↔ 3 ≤ d := by
  by_cases hd : d = 0
  · simp [hd]
  have hp : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  rw [Real.le_log_iff_exp_le hp]
  constructor
  · intro h
    have h2 : (2 : ℝ) < d := Real.exp_one_gt_two.trans_le h
    show 2 < d
    exact_mod_cast h2
  · intro h
    exact Real.exp_one_lt_three.le.trans (by exact_mod_cast h)

/-- Every admissible divisor threshold, including q itself when q ≥ 3. -/
def indices (q : ℕ) : Finset ℕ :=
  q.divisors.filter fun d => 3 ≤ d

/-- The summand for k = q counts the residue zero. -/
def score (m q d : ℕ) : ℝ :=
  (Real.log d)^m * ((∑ k ∈ q.divisors with d ≤ k, ((q / k).totient : ℝ)) / q)

def values (m q : ℕ) : Finset ℝ :=
  insert 0 ((indices q).image (score m q))

theorem values_nonempty (m q : ℕ) : (values m q).Nonempty :=
  ⟨0, mem_insert_self _ _⟩

theorem score_eq (m : ℕ) (hq : 0 < q) (hd : d ∈ indices q) :
    score m q d = (Real.log d)^m * gcdTail q (Real.log d) := by
  have he : (q.divisors.filter fun k => d ≤ k) =
      (q.divisors.filter fun k : ℕ => Real.log d ≤ Real.log k) := by
    apply filter_congr
    intro k hk
    have hd' := Nat.pos_of_mem_divisors (mem_filter.mp hd).1
    have hk' := Nat.pos_of_mem_divisors hk
    rw [Real.log_le_log_iff (Nat.cast_pos.mpr hd') (Nat.cast_pos.mpr hk'), Nat.cast_le]
  rw [score, gcdTail_eq_sum hq, he]
  simp_rw [div_eq_mul_inv, sum_mul]

/-- Raising the threshold preserves all ties at the first surviving divisor. -/
theorem first_divisor (hq : 0 < q) (hu : 1 ≤ u) (hn : (divTail q u).Nonempty) :
    ∃ d ∈ indices q, u ≤ Real.log d ∧ gcdTail q u = gcdTail q (Real.log d) := by
  obtain ⟨d, hd, hmin⟩ := exists_min_image _ (fun d : ℕ => Real.log d) hn
  obtain ⟨hdq, hud⟩ := mem_filter.mp hd
  refine ⟨d, mem_filter.mpr ⟨hdq, (one_le_log_nat_iff d).mp (hu.trans hud)⟩, hud, ?_⟩
  have he : divTail q u = divTail q (Real.log d) := by
    ext k
    constructor
    · intro hk
      exact mem_filter.mpr ⟨(mem_filter.mp hk).1, hmin k hk⟩
    · intro hk
      obtain ⟨hkq, hdk⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨hkq, hud.trans hdk⟩
  rw [gcdTail_eq_sum hq, gcdTail_eq_sum hq]
  unfold divTail at he
  rw [he]

/-- Exact finite maximum for every exponent, including m = 0. -/
theorem gcdWeak_eq_max (m : ℕ) (hq : 0 < q) :
    gcdWeak m q = (values m q).max' (values_nonempty m q) := by
  apply le_antisymm
  · apply csSup_le (Set.nonempty_Ici.image _)
    rintro _ ⟨u, hu, rfl⟩
    change 1 ≤ u at hu
    change u^m * gcdTail q u ≤ _
    by_cases hn : (divTail q u).Nonempty
    · obtain ⟨d, hd, hud, he⟩ := first_divisor hq hu hn
      have hv : score m q d ∈ values m q :=
        mem_insert_of_mem (mem_image_of_mem _ hd)
      refine le_trans ?_ (le_max' _ _ hv)
      rw [score_eq m hq hd, he]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hu) hud m)
        (gcdTail_nonneg q _)
    · have he := not_nonempty_iff_eq_empty.mp hn
      unfold divTail at he
      rw [gcdTail_eq_sum hq, he, sum_empty, mul_zero]
      exact le_max' _ _ (mem_insert_self _ _)
  · apply max'_le
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact gcdWeak_nonneg m hq
    · obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
      rw [score_eq m hq hd]
      exact le_gcdWeak m hq ((one_le_log_nat_iff d).mpr (mem_filter.mp hd).2)

/-- With no eligible divisor the only candidate is zero. -/
theorem gcdWeak_eq_zero_of_le_two (m : ℕ) (hq : 0 < q) (hq₂ : q ≤ 2) :
    gcdWeak m q = 0 := by
  have he : indices q = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro d hd
    have := Nat.le_of_dvd hq (Nat.dvd_of_mem_divisors hd)
    omega
  rw [gcdWeak_eq_max m hq]
  simp [values, he]

end

end GrossCrossings.Directional.FrobeniusGcdEndpoints
