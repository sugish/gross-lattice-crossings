import GrossCrossings.Directional.FrobeniusWitness

/-!
# Assigning positive coordinates to dyadic boxes

The half-open intervals include the upper endpoint. An integer logarithm
of a natural quotient determines the unique level without real rounding.
-/

open Finset

namespace GrossCrossings.Directional.FrobeniusDyadic

variable {ι : Type*} {q a : ℕ} {j : ι → ℕ} {l : ι}

/-- The side length at one coordinate of a dyadic box. -/
noncomputable def side (q : ℕ) (j : ι → ℕ) (i : ι) : ℝ :=
  (q : ℝ) / 2 ^ (j i)

/-- Level zero contains the coordinates strictly above half of `q`. -/
def level (q a : ℕ) : ℕ := Nat.log 2 (q / a)

theorem level_le (q a : ℕ) : level q a ≤ q :=
  (Nat.log_le_self 2 (q / a)).trans (Nat.div_le_self q a)

theorem inside (hq : 0 < q) (ha : 0 < a) (haq : a ≤ q) :
    (q : ℝ) / 2 ^ (level q a) / 2 < a ∧
    (a : ℝ) ≤ (q : ℝ) / 2 ^ (level q a) := by
  have hp : 1 ≤ q / a := (Nat.div_self hq).symm.le.trans (Nat.div_le_div_left haq ha)
  have hl : 2 ^ level q a * a ≤ q :=
    (Nat.le_div_iff_mul_le ha).mp (Nat.pow_log_le_self 2 (Nat.ne_of_gt hp))
  have hu : q < 2 ^ (level q a + 1) * a :=
    (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
  constructor
  · rw [div_div, ← pow_succ, div_lt_iff₀ (by positivity), mul_comm]
    exact_mod_cast hu
  · rw [le_div_iff₀ (by positivity), mul_comm]
    exact_mod_cast hl

/-- No positive coordinate belongs to two different boxes. -/
theorem unique_level {u : ℕ} (hq : 0 < q) (ha : 0 < a) (haq : a ≤ q)
    (hlo : (q : ℝ) / 2 ^ u / 2 < a) (hhi : (a : ℝ) ≤ (q : ℝ) / 2 ^ u) :
    u = level q a := by
  obtain ⟨hl, hh⟩ := inside hq ha haq
  have ht (i k : ℕ) (hik : i < k) : (q : ℝ) / 2 ^ k ≤ (q : ℝ) / 2 ^ i / 2 := by
    rw [div_div, ← pow_succ]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (by norm_num) hik)
  rcases lt_trichotomy u (level q a) with h | h | h
  · exact False.elim (hlo.not_ge (hh.trans (ht _ _ h)))
  · exact h
  · exact False.elim (hl.not_ge (hhi.trans (ht _ _ h)))

theorem side_pos (hq : 0 < q) (j : ι → ℕ) (i : ι) : 0 < side q j i := by
  unfold side
  positivity

theorem side_le_q (q : ℕ) (j : ι → ℕ) (i : ι) : side q j i ≤ q :=
  div_le_self (by positivity) (one_le_pow₀ (by norm_num))

theorem side_antitone (q : ℕ) {i : ι} (h : j i ≤ j l) :
    side q j l ≤ side q j i :=
  div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by norm_num) h)

/-- A largest exponent gives a shortest side, including ties. -/
theorem side_min (h : ∀ i, j i ≤ j l) (i : ι) : side q j l ≤ side q j i :=
  side_antitone q (h i)

/-- The product depends only on the sum of the exponents. -/
theorem prod_side [Fintype ι] (q : ℕ) (j : ι → ℕ) :
    (∏ i, side q j i) = (q : ℝ) ^ Fintype.card ι / 2 ^ (∑ i, j i) := by
  simp only [side, prod_div_distrib, prod_const, card_univ, prod_pow_eq_pow_sum]

/-- The exponent range can be shortened from `q` to `log₂ q`. -/
theorem level_le_log (q a : ℕ) : level q a ≤ Nat.log 2 q :=
  Nat.log_mono_right (Nat.div_le_self q a)

/-- Dyadic address of an ordered tuple. -/
def address (q : ℕ) (x : ι → ℕ) : ι → ℕ := fun i => level q (x i)

def InBox (q : ℕ) (j : ι → ℕ) (x : ι → ℕ) : Prop :=
  ∀ i, side q j i / 2 < x i ∧ (x i : ℝ) ≤ side q j i

theorem inBox_iff {x : ι → ℕ} (hq : 0 < q) (hx : ∀ i, 0 < x i ∧ x i ≤ q) :
    InBox q j x ↔ address q x = j := by
  constructor
  · intro hb
    funext i
    exact (unique_level hq (hx i).1 (hx i).2 (hb i).1 (hb i).2).symm
  · rintro rfl
    exact fun i => inside hq (hx i).1 (hx i).2

/-- Any box containing a tuple with positive integral coordinates has all sides
at least one. -/
theorem side_one_le {x : ι → ℕ} (hq : 0 < q) (hx : InBox q j x) (i : ι) :
    1 ≤ side q j i := by
  have hp : (0 : ℝ) < x i := (half_pos (side_pos hq j i)).trans (hx i).1
  have hp' : 0 < x i := by exact_mod_cast hp
  exact le_trans (by exact_mod_cast (show 1 ≤ x i from hp') : (1 : ℝ) ≤ x i) (hx i).2

section Counting

variable [Fintype ι]

theorem exists_shortest_side [Nonempty ι] (q : ℕ) (j : ι → ℕ) :
    ∃ l, (∀ i, j i ≤ j l) ∧ ∀ i, side q j l ≤ side q j i := by
  obtain ⟨l, _, hl⟩ := univ.exists_max_image j univ_nonempty
  have hm := fun i => hl i (mem_univ i)
  exact ⟨l, hm, side_min hm⟩

theorem prod_bounds [Nonempty ι] {x : ι → ℕ} (hq : 0 < q) (hx : InBox q j x) :
    (∏ i, side q j i) / 2 ^ Fintype.card ι < ∏ i, (x i : ℝ) ∧
    (∏ i, (x i : ℝ)) ≤ ∏ i, side q j i := by
  constructor
  · have hb : (∏ i, side q j i / 2) < ∏ i, (x i : ℝ) :=
      prod_lt_prod_of_nonempty (fun i _ => half_pos (side_pos hq j i))
        (fun i _ => (hx i).1) univ_nonempty
    rwa [prod_div_distrib, prod_const, card_univ] at hb
  · exact prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun i _ => (hx i).2)

/-- It suffices to sum over this finite set of addresses. -/
noncomputable def levels (ι : Type*) [Fintype ι] (q : ℕ) : Finset (ι → ℕ) := by
  classical
  exact Fintype.piFinset fun _ : ι => range (Nat.log 2 q + 1)

theorem address_mem (q : ℕ) (x : ι → ℕ) : address q x ∈ levels ι q := by
  classical
  exact Fintype.mem_piFinset.mpr fun i => mem_range.mpr (Nat.lt_succ_of_le (level_le_log q (x i)))

/-- A finite subfamily in one box. -/
noncomputable def inBox (q : ℕ) (S : Finset (ι → ℕ)) (j : ι → ℕ) : Finset (ι → ℕ) := by
  classical
  exact S.filter (InBox q j)

omit [Fintype ι] in
theorem mem_inBox {S : Finset (ι → ℕ)} {x : ι → ℕ} :
    x ∈ inBox q S j ↔ x ∈ S ∧ InBox q j x := by
  classical
  exact mem_filter

/-- The factor from summing over boxes is exactly one, even on dyadic boundaries. -/
theorem card_partition (hq : 0 < q) (S : Finset (ι → ℕ))
    (hS : ∀ x ∈ S, ∀ i, 0 < x i ∧ x i ≤ q) :
    S.card = ∑ j ∈ levels ι q, (inBox q S j).card := by
  classical
  have hm : Set.MapsTo (address (ι := ι) q) (↑S : Set (ι → ℕ)) ↑(levels ι q) := by
    intro x _
    exact address_mem q x
  rw [card_eq_sum_card_fiberwise hm]
  apply sum_congr rfl
  intro j _
  congr 1
  ext x
  rw [mem_filter, mem_inBox]
  exact and_congr_right fun hx => (inBox_iff hq (hS x hx)).symm

end Counting


end GrossCrossings.Directional.FrobeniusDyadic
