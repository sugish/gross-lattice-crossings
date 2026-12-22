import GrossCrossings.Directional.SignFiberArc
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Int.Interval
import Mathlib.NumberTheory.Divisors

/-!
# Counting a translated uniform grid on a circle

An interval of length at most one traps all its endpoint conventions
between the open and closed lifts to the line. The open lift is injective
modulo the grid size, even at length one. The resulting count has error
at most one, uniformly in the offset and including arcs of radius zero.
-/

namespace GrossCrossings.Directional.SignFiberArcCount

open Finset MeasureTheory
open scoped ENNReal
noncomputable section

variable {a b : ℝ} {n : ℕ}

/-- Upper estimate counting both endpoints. -/
theorem closed_le (hab : a ≤ b) :
    ((Icc ⌈a⌉ ⌊b⌋).card : ℝ) ≤ b - a + 1 := by
  rw [Int.card_Icc]
  by_cases h : 0 ≤ ⌊b⌋ + 1 - ⌈a⌉
  · have he : ((⌊b⌋ + 1 - ⌈a⌉).toNat : ℝ) = (⌊b⌋ : ℝ) + 1 - ⌈a⌉ := by
      exact_mod_cast Int.toNat_of_nonneg h
    rw [he]
    linarith [Int.floor_le b, Int.le_ceil a]
  · rw [Int.toNat_eq_zero.mpr (by omega), Nat.cast_zero]
    linarith

/-- Lower estimate excluding both endpoints. -/
theorem le_open (a b : ℝ) :
    b - a - 1 ≤ ((Ioo ⌊a⌋ ⌈b⌉).card : ℝ) := by
  rw [Int.card_Ioo]
  have h : (⌈b⌉ : ℝ) - ⌊a⌋ - 1 ≤ ((⌈b⌉ - ⌊a⌋ - 1).toNat : ℝ) := by
    exact_mod_cast (show ⌈b⌉ - ⌊a⌋ - 1 ≤ ((⌈b⌉ - ⌊a⌋ - 1).toNat : ℤ) by omega)
  linarith [Int.le_ceil b, Int.floor_le a]

private def residue (hn : 0 < n) (z : ℤ) : Fin n :=
  ⟨(z % n).toNat, by
    have h : 0 < (n : ℤ) := by exact_mod_cast hn
    have := Int.emod_lt_of_pos z h
    omega⟩

private theorem residue_val (hn : 0 < n) (z : ℤ) :
    ((residue hn z).val : ℤ) = z % n := by
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

private theorem lift_residue (hn : 0 < n) (z : ℤ) :
    (z : ℝ) / n = (residue hn z).val / (n : ℝ) + ((z / (n : ℤ) : ℤ) : ℝ) := by
  have he := Int.emod_add_mul_ediv z n
  rw [← residue_val hn] at he
  have he' : ((residue hn z).val : ℝ) + n * ((z / (n : ℤ) : ℤ) : ℝ) = z := by
    exact_mod_cast he
  have h : (n : ℝ) ≠ 0 := by positivity
  field_simp
  linarith

private theorem residue_lift (hn : 0 < n) (i : Fin n) (z : ℤ) :
    residue hn ((i.val : ℤ) + n * z) = i := by
  apply Fin.ext
  apply Int.natCast_inj.mp
  rw [residue_val, Int.add_mul_emod_self_left, Int.emod_eq_of_lt]
  · exact Int.natCast_nonneg _
  · exact_mod_cast i.isLt

private theorem residue_inj (hn : 0 < n) (hlen : b - a ≤ 1) :
    Set.InjOn (residue hn) (↑(Ioo ⌊a * n⌋ ⌈b * n⌉) : Set ℤ) := by
  have hn' : 0 < (n : ℝ) := by positivity
  have hi (z : ℤ) (hz : z ∈ Ioo ⌊a * n⌋ ⌈b * n⌉) :
      a < (residue hn z).val / (n : ℝ) + ((z / (n : ℤ) : ℤ) : ℝ) ∧
      (residue hn z).val / (n : ℝ) + ((z / (n : ℤ) : ℤ) : ℝ) < b := by
    rw [← lift_residue, lt_div_iff₀ hn', div_lt_iff₀ hn']
    exact ⟨Int.floor_lt.mp (mem_Ioo.mp hz).1, Int.lt_ceil.mp (mem_Ioo.mp hz).2⟩
  intro z hz w hw he
  have h₁ := hi z hz
  have h₂ := hi w hw
  rw [he] at h₁
  have ha : z / (n : ℤ) < w / (n : ℤ) + 1 := by
    exact_mod_cast (show ((z / (n : ℤ) : ℤ) : ℝ) < ((w / (n : ℤ) : ℤ) : ℝ) + 1 by linarith)
  have hb : w / (n : ℤ) < z / (n : ℤ) + 1 := by
    exact_mod_cast (show ((w / (n : ℤ) : ℤ) : ℝ) < ((z / (n : ℤ) : ℤ) : ℝ) + 1 by linarith)
  have heq : z / (n : ℤ) = w / (n : ℤ) := by omega
  have hm : z % n = w % n := by rw [← residue_val hn, ← residue_val hn, he]
  have eq := Int.emod_add_mul_ediv z n
  rw [hm, heq, Int.emod_add_mul_ediv] at eq
  exact eq.symm

/-- A grid count for any lift of an arc and any choice of endpoints.
The lift may cross zero. The two hypotheses include every interior
point and exclude everything outside the closed arc. -/
theorem arc_count (hn : 0 < n) (S : Finset (Fin n)) (hab : a ≤ b) (hlen : b - a ≤ 1)
    (hin : ∀ (i : Fin n) (z : ℤ), a < i.val / (n : ℝ) + z →
      i.val / (n : ℝ) + z < b → i ∈ S)
    (hout : ∀ i ∈ S, ∃ z : ℤ, a ≤ i.val / (n : ℝ) + z ∧ i.val / (n : ℝ) + z ≤ b) :
    |(S.card : ℝ) - (b - a) * n| ≤ 1 := by
  have hn' : 0 < (n : ℝ) := by positivity
  have hlo : (Ioo ⌊a * n⌋ ⌈b * n⌉).image (residue hn) ⊆ S := by
    intro i hi
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hi
    apply hin _ (z / n)
    · rw [← lift_residue, lt_div_iff₀ hn']
      exact Int.floor_lt.mp (mem_Ioo.mp hz).1
    · rw [← lift_residue, div_lt_iff₀ hn']
      exact Int.lt_ceil.mp (mem_Ioo.mp hz).2
  have hhi : S ⊆ (Icc ⌈a * n⌉ ⌊b * n⌋).image (residue hn) := by
    intro i hi
    obtain ⟨z, hl, hu⟩ := hout i hi
    refine mem_image.mpr ⟨i.val + (n : ℤ) * z, ?_, residue_lift hn i z⟩
    rw [mem_Icc, Int.ceil_le, Int.le_floor]
    push_cast
    have h₁ := mul_le_mul_of_nonneg_right hl hn'.le
    have h₂ := mul_le_mul_of_nonneg_right hu hn'.le
    rw [add_mul, div_mul_cancel₀ _ hn'.ne'] at h₁ h₂
    constructor <;> linarith
  have lo := card_le_card hlo
  rw [card_image_of_injOn (residue_inj hn hlen)] at lo
  have hi := (card_le_card hhi).trans card_image_le
  have h₁ := (le_open (a * n) (b * n)).trans (Nat.cast_le.mpr lo)
  have h₂ := (Nat.cast_le.mpr hi).trans (closed_le (mul_le_mul_of_nonneg_right hab hn'.le))
  rw [abs_le]
  constructor <;> linarith

/-- A translated grid with centered real representatives. -/
def centered (t : ℝ) (i : Fin n) : ℝ :=
  let x := t + i.val / (n : ℝ)
  x - round x

/-- Central closed arcs, including radii zero and one half. -/
theorem centered_count (hn : 0 < n) (t : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) :
    |((univ.filter fun i : Fin n => |centered t i| ≤ a).card : ℝ) - 2 * a * n| ≤ 1 := by
  rw [show 2 * a = (a - t) - (-a - t) by ring]
  refine arc_count (a := -a - t) (b := a - t) hn _ (by linarith) (by linarith) ?_ ?_
  · intro i z hl hu
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    refine (round_le (t + i.val / (n : ℝ)) (-z)).trans ?_
    rw [Int.cast_neg, sub_neg_eq_add, abs_le]
    constructor <;> linarith
  · intro i hi
    have h := abs_le.mp (mem_filter.mp hi).2
    unfold centered at h
    dsimp only at h
    refine ⟨-round (t + i.val / (n : ℝ)), ?_⟩
    rw [Int.cast_neg]
    constructor <;> linarith

/-- Uniform weights on a complete residue system. -/
def grid (n : ℕ) : Measure (Fin n) :=
  (n : ℝ≥0∞)⁻¹ • Measure.count

theorem grid_real (S : Finset (Fin n)) : (grid n).real (↑S) = (S.card : ℝ) / n := by
  rw [grid, Measure.real_def, Measure.smul_apply, Measure.count_apply_finset, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, div_eq_inv_mul]

theorem grid_probability (hn : 0 < n) : IsProbabilityMeasure (grid n) := by
  constructor
  rw [← coe_univ, grid, Measure.smul_apply, Measure.count_apply_finset, smul_eq_mul,
    card_univ, Fintype.card_fin]
  exact ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _)

/-- The input of the section integral for one complete translated grid. -/
theorem grid_arcBound (hn : 0 < n) (t : ℝ) {h : ℝ} (hh : h ≤ 1 / 2) :
    SignFiberArc.ArcBound (grid n) (centered t) h (1 / n) := by
  intro a ha
  have he : {i : Fin n | |centered t i| ≤ a} =
      ↑(univ.filter fun i : Fin n => |centered t i| ≤ a) := by
    ext i
    simp
  rw [he, grid_real]
  have hpos : 0 < (n : ℝ) := by positivity
  have hb := div_le_div_of_nonneg_right (centered_count hn t ha.1 (ha.2.trans hh)) hpos.le
  rwa [← abs_of_pos hpos, ← abs_div, abs_of_pos hpos, sub_div, mul_div_cancel_right₀ _ hpos.ne'] at hb

private theorem fin_range_eq (m : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (univ.filter fun i : Fin m => P i.val).card = ((range m).filter P).card := by
  refine card_bij (fun i _ => i.val) ?_ ?_ ?_
  · intro i hi
    exact mem_filter.mpr ⟨mem_range.mpr i.isLt, (mem_filter.mp hi).2⟩
  · exact fun _ _ _ _ h => Fin.ext h
  · intro j hj
    obtain ⟨hj, hp⟩ := mem_filter.mp hj
    exact ⟨⟨j, mem_range.mp hj⟩, mem_filter.mpr ⟨mem_univ _, hp⟩, rfl⟩

/-- On the d-divisible subgrid the denominator becomes n/d. The same
unit error applies to every divisor, ready for Möbius inversion. -/
theorem subgrid_count (hn : 0 < n) (P : ℕ → Prop) [DecidablePred P]
    (hab : a ≤ b) (hlen : b - a ≤ 1)
    (hin : ∀ i : ℕ, i < n → ∀ z : ℤ, a < i / (n : ℝ) + z →
      i / (n : ℝ) + z < b → P i)
    (hout : ∀ i : ℕ, i < n → P i → ∃ z : ℤ,
      a ≤ i / (n : ℝ) + z ∧ i / (n : ℝ) + z ≤ b) :
    ∀ d ∈ n.divisors, |(((range (n / d)).filter fun i => P (d * i)).card : ℝ) -
      ((n / d : ℕ) : ℝ) * (b - a)| ≤ 1 := by
  intro d hd
  have hdvd := (Nat.mem_divisors.mp hd).1
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn
  have hm := Nat.div_pos (Nat.le_of_dvd hn hdvd) hdpos
  have hmul := Nat.mul_div_cancel' hdvd
  have hlt (i : Fin (n / d)) : d * i.val < n := by
    exact (Nat.mul_lt_mul_of_pos_left i.isLt hdpos).trans_eq hmul
  have hq (i : Fin (n / d)) :
      ((d * i.val : ℕ) : ℝ) / n = i.val / ((n / d : ℕ) : ℝ) := by
    have h : (d : ℝ) * ((n / d : ℕ) : ℝ) = n := by exact_mod_cast hmul
    rw [Nat.cast_mul, ← h, mul_div_mul_left _ _ (by positivity : (d : ℝ) ≠ 0)]
  rw [← fin_range_eq (n / d) (fun i => P (d*i)), mul_comm _ (b - a)]
  refine arc_count hm _ hab hlen ?_ ?_
  · intro i z hl hu
    refine mem_filter.mpr ⟨mem_univ _, hin _ (hlt i) z ?_ ?_⟩
    · rwa [hq]
    · rwa [hq]
  · intro i hi
    have h := hout _ (hlt i) (mem_filter.mp hi).2
    rwa [hq] at h

/-- Centered coordinate as a function of the numerator, with period n. -/
def shifted (n : ℕ) (t : ℝ) (i : ℕ) : ℝ :=
  let x := t + i / (n : ℝ)
  x - round x

/-- Specialization to the central closed arcs used by the section integral. -/
theorem centered_subgrid_count (hn : 0 < n) (t : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) :
    ∀ d ∈ n.divisors, |(((range (n / d)).filter fun i =>
      |shifted n t (d * i)| ≤ a).card : ℝ) - ((n / d : ℕ) : ℝ) * (2 * a)| ≤ 1 := by
  rw [show 2 * a = (a - t) - (-a - t) by ring]
  refine subgrid_count (a := -a - t) (b := a - t) hn
    (fun i => |shifted n t i| ≤ a) (by linarith) (by linarith) ?_ ?_
  · intro i _ z hl hu
    refine (round_le (t + i / (n : ℝ)) (-z)).trans ?_
    rw [Int.cast_neg, sub_neg_eq_add, abs_le]
    constructor <;> linarith
  · intro i _ hi
    have h := abs_le.mp hi
    unfold shifted at h
    dsimp only at h
    refine ⟨-round (t + i / (n : ℝ)), ?_⟩
    rw [Int.cast_neg]
    constructor <;> linarith

end
end GrossCrossings.Directional.SignFiberArcCount
