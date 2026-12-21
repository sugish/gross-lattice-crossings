import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting nonzero errors in a fixed row

For each admissible `t` there only has to exist an integer `b`.
We count a union of residue fibres, so no uniqueness of that integer
is needed. All estimates are uniform in the fixed coefficient.
-/

open Finset

namespace GrossCrossings.Directional.FrobeniusNonzero

variable {q a t : ℕ} {D δ m : ℝ}

/-- Residues admitting at least one nonzero integer error of size at most `D`. -/
noncomputable def eligible (q a : ℕ) (D : ℝ) : Finset ℕ := by
  classical
  exact (range q).filter (fun t => ∃ b : ℤ,
    (t : ℤ) * a - q * b ≠ 0 ∧ |(t : ℝ) * a - q * b| ≤ D)

theorem mem_eligible : t ∈ eligible q a D ↔
    t < q ∧ ∃ b : ℤ, (t : ℤ) * a - q * b ≠ 0 ∧ |(t : ℝ) * a - q * b| ≤ D := by
  classical
  simp only [eligible, mem_filter, mem_range]

/-- The fibre of one signed residue class. -/
def fibre (q a : ℕ) (H : ℤ) : Finset ℕ :=
  (range q).filter (fun t => (t : ℤ) * a ≡ H [ZMOD q])

theorem card_fibre_le (hq : 0 < q) (a : ℕ) (H : ℤ) :
    (fibre q a H).card ≤ Nat.gcd q a := by
  let g := Nat.gcd q a
  let v := q / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hq
  have hv : 0 < v := Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_left ..)) hg
  have hq' : g * v = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  apply le_trans _ (card_range g).le
  apply card_le_card_of_injOn (fun t => t / v)
  · intro t ht
    apply mem_range.mpr
    rw [Nat.div_lt_iff_lt_mul hv, hq']
    exact mem_range.mp (mem_filter.mp ht).1
  · intro t ht u hu he
    have hm : (t : ℤ) * a ≡ (u : ℤ) * a [ZMOD q] :=
      (mem_filter.mp ht).2.trans (mem_filter.mp hu).2.symm
    have hm' : t * a ≡ u * a [MOD q] :=
      Int.natCast_modEq_iff.mp (by simpa only [Nat.cast_mul] using hm)
    have hr : t % v = u % v := hm'.cancel_right_div_gcd hq
    change t / v = u / v at he
    calc
      t = t % v + v * (t / v) := (Nat.mod_add_div t v).symm
      _ = u % v + v * (u / v) := by rw [hr, he]
      _ = u := Nat.mod_add_div u v

private def nonzeroBox (M : ℕ) : Finset ℤ :=
  (Icc (-(M : ℤ)) (M : ℤ)).erase 0

private theorem card_nonzeroBox (M : ℕ) : (nonzeroBox M).card = 2 * M := by
  have hzero : (0 : ℤ) ∈ Icc (-(M : ℤ)) (M : ℤ) := mem_Icc.mpr (by omega)
  rw [nonzeroBox, card_erase_of_mem hzero, Int.card_Icc]
  omega

/-- Keeping the floor shows that a nonempty fibre union forces `gcd(q,a) ≤ D`. -/
theorem card_eligible_floor (hq : 0 < q) (a : ℕ) (D : ℝ) :
    (eligible q a D).card ≤ 2 * ⌊D / (Nat.gcd q a : ℝ)⌋₊ * Nat.gcd q a := by
  let g := Nat.gcd q a
  let M := ⌊D / g⌋₊
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hq
  have hdq : (g : ℤ) ∣ (q : ℤ) := by exact_mod_cast Nat.gcd_dvd_left q a
  have hda : (g : ℤ) ∣ (a : ℤ) := by exact_mod_cast Nat.gcd_dvd_right q a
  have hs : eligible q a D ⊆ (nonzeroBox M).biUnion (fun j => fibre q a (g * j)) := by
    intro t ht
    obtain ⟨htq, b, hn, hD⟩ := mem_eligible.mp ht
    have hd : (g : ℤ) ∣ (t : ℤ) * a - q * b :=
      dvd_sub (dvd_mul_of_dvd_right hda t) (dvd_mul_of_dvd_left hdq b)
    obtain ⟨j, hj⟩ := hd
    have hj₀ : j ≠ 0 := by
      rintro rfl
      simp at hj
      exact hn hj
    have hreal : (t : ℝ) * a - q * b = (g : ℝ) * j := by exact_mod_cast hj
    rw [hreal, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_comm] at hD
    have he : (j.natAbs : ℝ) ≤ D / g := by
      rw [Nat.cast_natAbs, Int.cast_abs]
      exact (le_div_iff₀ (by positivity)).mpr hD
    have hle : j.natAbs ≤ M := (Nat.le_floor_iff ((Nat.cast_nonneg _).trans he)).mpr he
    apply mem_biUnion.mpr
    refine ⟨j, mem_erase.mpr ⟨hj₀, mem_Icc.mpr (by omega)⟩, ?_⟩
    apply mem_filter.mpr
    refine ⟨mem_range.mpr htq, ?_⟩
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-b, ?_⟩
    rw [← hj]
    ring
  have hc := (card_le_card hs).trans (card_biUnion_le_card_mul _ _ g
    (fun j _ => card_fibre_le hq a _))
  rwa [card_nonzeroBox] at hc

theorem card_eligible (hq : 0 < q) (a : ℕ) (hD : 0 ≤ D) :
    ((eligible q a D).card : ℝ) ≤ 2 * D := by
  have hg : 0 < Nat.gcd q a := Nat.gcd_pos_of_pos_left _ hq
  have hm := (le_div_iff₀ (by positivity : (0 : ℝ) < Nat.gcd q a)).mp
    (Nat.floor_le (div_nonneg hD (Nat.cast_nonneg _)))
  apply le_trans (Nat.cast_le.mpr (card_eligible_floor hq a D))
  push_cast
  linarith

/-- A version for any collection of residues, including `1 ≤ t < q`. -/
theorem count_residues (hq : 0 < q) (hD : 0 ≤ D) (S : Finset ℕ)
    (h : ∀ t ∈ S, t < q ∧ ∃ b : ℤ,
      (t : ℤ) * a - q * b ≠ 0 ∧ |(t : ℝ) * a - q * b| ≤ D) :
    (S.card : ℝ) ≤ 2 * D := by
  have hs : S ⊆ eligible q a D := fun t ht => mem_eligible.mpr (h t ht)
  exact (Nat.cast_le.mpr (card_le_card hs)).trans (card_eligible hq a hD)

/-- Pairs in the order (coefficient, residue). The coefficient may be anywhere
in the full interval `0 < a ≤ m`. -/
noncomputable def pairs (q : ℕ) (δ m : ℝ) : Finset (ℕ × ℕ) :=
  (Ioc 0 ⌊m⌋₊).biUnion fun a => {a} ×ˢ eligible q a (δ * q * m)

theorem mem_pairs (hm : 0 ≤ m) :
    (a, t) ∈ pairs q δ m ↔ 0 < a ∧ (a : ℝ) ≤ m ∧ t < q ∧ ∃ b : ℤ,
      (t : ℤ) * a - q * b ≠ 0 ∧ |(t : ℝ) * a - q * b| ≤ δ * q * m := by
  simp only [pairs, mem_biUnion, mem_Ioc, mem_product, mem_singleton, mem_eligible,
    Nat.le_floor_iff hm]
  constructor
  · rintro ⟨u, ⟨hp, hu⟩, he, ht⟩
    subst u
    exact ⟨hp, hu, ht⟩
  · rintro ⟨hp, ha, ht⟩
    exact ⟨a, ⟨hp, ha⟩, rfl, ht⟩

theorem card_pairs (hq : 0 < q) (hδ : 0 ≤ δ) (hm : 0 ≤ m) :
    ((pairs q δ m).card : ℝ) ≤ 2 * δ * q * m ^ 2 := by
  unfold pairs
  calc
    _ ≤ ∑ a ∈ Ioc 0 ⌊m⌋₊, ((eligible q a (δ * q * m)).card : ℝ) := by
      rw [← Nat.cast_sum]
      apply Nat.cast_le.mpr
      apply le_trans card_biUnion_le
      simp only [card_product, card_singleton, one_mul, le_refl]
    _ ≤ ∑ _ ∈ Ioc 0 ⌊m⌋₊, 2 * (δ * q * m) :=
      sum_le_sum fun a _ => card_eligible hq a (by positivity)
    _ ≤ m * (2 * (δ * q * m)) := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]
      exact mul_le_mul_of_nonneg_right (Nat.floor_le hm) (by positivity)
    _ = _ := by ring

/-- Use the bound without rebuilding the family of pairs. -/
theorem count_pairs (hq : 0 < q) (hδ : 0 ≤ δ) (hm : 0 ≤ m) (S : Finset (ℕ × ℕ))
    (h : ∀ p ∈ S, 0 < p.1 ∧ (p.1 : ℝ) ≤ m ∧ p.2 < q ∧ ∃ b : ℤ,
      (p.2 : ℤ) * p.1 - q * b ≠ 0 ∧ |(p.2 : ℝ) * p.1 - q * b| ≤ δ * q * m) :
    (S.card : ℝ) ≤ 2 * δ * q * m ^ 2 := by
  have hs : S ⊆ pairs q δ m := fun p hp => (mem_pairs hm).mpr (h p hp)
  exact (Nat.cast_le.mpr (card_le_card hs)).trans (card_pairs hq hδ hm)


end GrossCrossings.Directional.FrobeniusNonzero
