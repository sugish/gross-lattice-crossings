import GrossCrossings.Directional.CrossDual
import GrossCrossings.Directional.GapOrthogonal
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Int.GCD
import Mathlib.Data.Finset.Prod

/-!
# Inverse-residue completion at one block

For (TA4) the coefficient at n counts the witnesses s*w = q, weighted
by the character of n*w. A second expression uses the congruence t*s = n.
Neither the coefficient identity nor the energy bound needs s to be a unit.
-/

open Finset AddChar ZMod
open scoped ComplexConjugate

noncomputable section

namespace GrossCrossings.Directional.ThinArc

variable {d : ℕ} [NeZero d]

/-- Number of witnesses, with s counted before reduction modulo d. -/
def multiplicity (S : Finset ℤ) (Q : ℕ) (w : ZMod d) : ℕ :=
  ∑ s ∈ S, ∑ q ∈ Icc 1 Q, if s * w = (q : ZMod d) then 1 else 0

def coeff (S : Finset ℤ) (Q : ℕ) (n : ZMod d) : ℂ :=
  ∑ w : ZMod d, (multiplicity S Q w : ℂ) * stdAddChar (w*n)

def interval (Q : ℕ) (t : ZMod d) : ℂ :=
  ∑ q ∈ Icc 1 Q, stdAddChar (t*(q : ZMod d))

def fibre (S : Finset ℤ) (t n : ZMod d) : Finset ℤ :=
  S.filter fun s => t*s = n

/-- Twisted fibre duality, including all nonunit and zero multipliers. -/
theorem dual (s q n : ZMod d) :
    (∑ w : ZMod d, if s*w = q then stdAddChar (w*n) else 0) =
      ∑ t : ZMod d, if t*s = n then stdAddChar (t*q) else 0 := by
  simpa only [sum_filter, mul_comm] using GapOrthogonal.transpose s q n

/-- Completion over all inverse residues. Different witnesses of the same
residue remain distinct until after formation of the square. -/
theorem coeff_eq (S : Finset ℤ) (Q : ℕ) (n : ZMod d) :
    coeff S Q n = ∑ t : ZMod d, ((fibre S t n).card : ℂ) * interval Q t := by
  calc
    _ = ∑ s ∈ S, ∑ q ∈ Icc 1 Q, ∑ w : ZMod d,
        if s*w = (q : ZMod d) then stdAddChar (w*n) else 0 := by
      unfold coeff multiplicity
      simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, sum_mul,
        ite_mul, one_mul, zero_mul]
      rw [sum_comm]
      exact sum_congr rfl fun s _ => sum_comm
    _ = ∑ s ∈ S, ∑ t : ZMod d, if t*s = n then interval Q t else 0 := by
      simp_rw [dual]
      refine sum_congr rfl fun s _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      by_cases h : t*s = n <;> simp [h, interval]
    _ = _ := by
      rw [sum_comm]
      simp only [← sum_filter, sum_const, nsmul_eq_mul, fibre]

/-- For n nonzero the zero frequency vanishes identically. -/
theorem coeff_bound (S : Finset ℤ) (Q : ℕ) {n : ZMod d} (hn : n ≠ 0) :
    ‖coeff S Q n‖ ≤ ∑ t ∈ univ.erase (0 : ZMod d),
      ((fibre S t n).card : ℝ) * ‖interval Q t‖ := by
  rw [coeff_eq, ← add_sum_erase _ _ (mem_univ (0 : ZMod d))]
  have h0 : fibre S 0 n = ∅ := by simp [fibre, hn.symm]
  rw [h0, card_empty, Nat.cast_zero, zero_mul, zero_add]
  simpa only [norm_mul, Complex.norm_natCast] using
    norm_sum_le (univ.erase (0 : ZMod d)) (fun t => ((fibre S t n).card : ℂ) * interval Q t)

variable {ι : Type*}

/-- Ordered-pair expansion with multiplicity. The phase is the difference of
the labels, so coincidence modulo d includes unequal indices. -/
theorem energy_eq (S : Finset ℤ) (Q : ℕ) (J : Finset ι) (f : ι → ZMod d) (b : ι → ℂ) :
    ((∑ w : ZMod d, (multiplicity S Q w : ℝ) * ‖CrossDual.packet J f b w‖^2 : ℝ) : ℂ) =
      ∑ a ∈ J, ∑ c ∈ J, b a * conj (b c) * coeff S Q (f a - f c) := by
  rw [Complex.ofReal_sum]
  calc
    _ = ∑ w : ZMod d, ∑ a ∈ J, ∑ c ∈ J,
        b a * conj (b c) * (multiplicity S Q w * stdAddChar (w * (f a - f c))) := by
      refine sum_congr rfl fun w _ => ?_
      rw [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.sq_norm, ← Complex.mul_conj]
      unfold CrossDual.packet
      rw [map_sum, sum_mul, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun c _ => ?_
      rw [map_mul (starRingEnd ℂ), mul_sub, sub_eq_add_neg, map_add_eq_mul,
        AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj]
      ring
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      simp only [coeff, mul_sum]

/-- A solution forces the output to be a multiple of the common divisor. -/
private theorem output_dvd (a : ZMod d) (w : ZMod d) (q : ℕ) (h : a*w = q) :
    a.val.gcd d ∣ q := by
  have hm : a.val * w.val ≡ q [MOD d] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, natCast_zmod_val, natCast_zmod_val, h]
  exact Nat.modEq_zero_iff_dvd.mp (((hm.of_dvd (Nat.gcd_dvd_right _ _)).symm).trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)))

private theorem scale_eq (a w z : ZMod d) (he : a*w = a*z) :
    a.val.gcd d * w.val ≡ a.val.gcd d * z.val [MOD d] := by
  have ha : (a.val.gcd d : ZMod d) = (a.val.gcdA d : ZMod d) * a := by
    have h := congrArg (fun n : ℤ => (n : ZMod d)) (Nat.gcd_eq_gcd_ab a.val d)
    simpa [mul_comm] using h
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_mul,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ha, mul_assoc, mul_assoc, he]

/-- The diagonal multiplicity for one s is at most Q.  The injection uses the
quotient of q by g and the integer part of g*w/d. In particular the lift
multiplicity g does not cost an extra divisor loss. -/
theorem count_one (a : ZMod d) (Q : ℕ) :
    (∑ w : ZMod d, ∑ q ∈ Icc 1 Q, if a*w = (q : ZMod d) then 1 else 0 : ℕ) ≤ Q := by
  let g := a.val.gcd d
  have hd : 0 < d := NeZero.pos _
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hd
  let F := (univ ×ˢ Icc 1 Q).filter fun p : ZMod d × ℕ => a*p.1 = p.2
  have count : F.card ≤ (Icc 1 (Q/g) ×ˢ range g).card := by
    apply card_le_card_of_injOn (fun p => (p.2 / g, g * p.1.val / d))
    · intro p hp
      obtain ⟨hb, he⟩ := mem_filter.mp hp
      obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_product.mp hb).2
      have hdv : g ∣ p.2 := output_dvd _ _ _ he
      refine mem_product.mpr ⟨mem_Icc.mpr ⟨?_, Nat.div_le_div_right hu⟩, mem_range.mpr ?_⟩
      · exact Nat.div_pos (Nat.le_of_dvd hl hdv) hg
      · exact (Nat.div_lt_iff_lt_mul hd).mpr (Nat.mul_lt_mul_of_pos_left p.1.val_lt hg)
    · intro p hp r hr he
      have hp' := (mem_filter.mp hp).2
      have hr' := (mem_filter.mp hr).2
      have hq : p.2 / g = r.2 / g := congrArg Prod.fst he
      have hw : g * p.1.val / d = g * r.1.val / d := congrArg Prod.snd he
      have eq : p.2 = r.2 := by
        have hpq : g ∣ p.2 := output_dvd _ _ _ hp'
        have hrq : g ∣ r.2 := output_dvd _ _ _ hr'
        exact (Nat.mul_div_cancel' hpq).symm.trans
          ((congrArg (g * ·) hq).trans (Nat.mul_div_cancel' hrq))
      refine Prod.ext ?_ eq
      rw [eq] at hp'
      have hmod : g*p.1.val % d = g*r.1.val % d := scale_eq a _ _ (hp'.trans hr'.symm)
      have h := Nat.mod_add_div (g*p.1.val) d
      rw [hmod, hw, Nat.mod_add_div] at h
      exact ZMod.val_injective d (Nat.eq_of_mul_eq_mul_left hg h.symm)
  rw [← sum_product', ← sum_filter, sum_const, smul_eq_mul, mul_one]
  refine count.trans ?_
  rw [card_product, Nat.card_Icc, card_range, Nat.add_sub_cancel]
  exact Nat.div_mul_le_self _ _

theorem coeff_zero_le (S : Finset ℤ) (Q : ℕ) :
    ‖coeff S Q (0 : ZMod d)‖ ≤ (S.card : ℝ) * Q := by
  have h : (∑ w : ZMod d, multiplicity S Q w) ≤ S.card * Q := by
    unfold multiplicity
    rw [sum_comm]
    simpa only [sum_const, smul_eq_mul] using
      sum_le_sum (s := S) (fun s _ => count_one (s : ZMod d) Q)
  simpa only [coeff, mul_zero, AddChar.map_zero_eq_one, mul_one, ← Nat.cast_sum,
    Complex.norm_natCast, Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr h

/-- Weighted mass of all ordered collisions among the inverse-phase labels. -/
def collisions (J : Finset ι) (f : ι → ZMod d) (b : ι → ℂ) : ℝ :=
  ∑ a ∈ J, ∑ c ∈ J, if f a = f c then ‖b a‖ * ‖b c‖ else 0

/-- Finite version of the source estimate at a fixed reduced denominator.
The input K concerns only a product congruence weighted by an interval sum.
The labels of different points of J need not be distinct. -/
theorem source (S : Finset ℤ) (Q : ℕ) (J : Finset ι) (f : ι → ZMod d) (b : ι → ℂ)
    (W : Finset (ZMod d))
    (hw : ∀ w ∈ W, ∃ s ∈ S, ∃ q ∈ Icc 1 Q, s*w = (q : ZMod d))
    {K : ℝ} (hK : 0 ≤ K)
    (hprod : ∀ n : ZMod d, n ≠ 0 →
      (∑ t ∈ univ.erase (0 : ZMod d), ((fibre S t n).card : ℝ) * ‖interval Q t‖) ≤ K) :
    (∑ w ∈ W, ‖CrossDual.packet J f b w‖^2) ≤
      (S.card : ℝ) * Q * collisions J f b + K * (∑ a ∈ J, ‖b a‖)^2 := by
  have he (w : ZMod d) : 0 ≤ (multiplicity S Q w : ℝ) * ‖CrossDual.packet J f b w‖^2 :=
    mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  calc
    _ ≤ ∑ w ∈ W, (multiplicity S Q w : ℝ) * ‖CrossDual.packet J f b w‖^2 := by
      refine sum_le_sum fun w hmem => le_mul_of_one_le_left (sq_nonneg _) ?_
      obtain ⟨s,hs,q,hq,heq⟩ := hw w hmem
      have hm : 1 ≤ multiplicity S Q w := by
        unfold multiplicity
        refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) hs)
        refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) hq)
        rw [if_pos heq]
      exact_mod_cast hm
    _ ≤ ∑ w : ZMod d, (multiplicity S Q w : ℝ) * ‖CrossDual.packet J f b w‖^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ W) (fun w _ _ => he w)
    _ = ‖∑ a ∈ J, ∑ c ∈ J, b a * conj (b c) * coeff S Q (f a - f c)‖ := by
      rw [← energy_eq, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sum_nonneg fun w _ => he w)]
    _ ≤ ∑ a ∈ J, ∑ c ∈ J, ‖b a‖ * ‖b c‖ * ‖coeff S Q (f a - f c)‖ := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
      simpa only [norm_mul, Complex.norm_conj] using
        norm_sum_le J (fun c => b a * conj (b c) * coeff S Q (f a - f c))
    _ ≤ _ := by
      rw [collisions, sq, sum_mul, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun a _ => ?_
      rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun c _ => ?_
      by_cases h : f a = f c
      · rw [if_pos h, h, sub_self, mul_comm _ ‖coeff S Q (0 : ZMod d)‖]
        exact (mul_le_mul_of_nonneg_right (coeff_zero_le S Q)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans
            (le_add_of_nonneg_right (mul_nonneg hK (mul_nonneg (norm_nonneg _) (norm_nonneg _))))
      · have hn : f a - f c ≠ 0 := sub_ne_zero.mpr h
        rw [if_neg h, mul_zero, zero_add, mul_comm _ ‖coeff S Q (f a - f c)‖]
        exact mul_le_mul_of_nonneg_right ((coeff_bound S Q hn).trans (hprod _ hn))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))

end GrossCrossings.Directional.ThinArc
