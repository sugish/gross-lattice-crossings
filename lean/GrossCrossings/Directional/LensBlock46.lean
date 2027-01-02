import GrossCrossings.Directional.LensData46
import Mathlib.Tactic.Ring

/-! # Sharp block maxima in the arithmetic progression test

Only one residue in each consecutive p-term block contributes to the valuation.
After dividing those terms by p, one recovers exactly the prefix that was
discarded at the first offset.
-/
namespace GrossCrossings.Directional.LensBlock46

open Finset LensData46

variable {p k u r : ℕ}

private def val (p u j : ℕ) : ℕ := padicValNat p ((p-1)*j+u)

/-- In a partial block following index pk, the only possible nonzero
valuation is at offset u. -/
private theorem tail_sum (hp : p.Prime) (hu : 0 < u) (hup : u < p) (hr : r ≤ p) (k : ℕ) :
    ∑ j ∈ range r, val p u (p*k+1+j) =
    if u ≤ r then 1+val p u k else 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have step (j : ℕ) (hj : j < r) (hne : j+1 ≠ u) : val p u (p*k+1+j) = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    intro hd
    have heq : (p-1)*(p*k+1+j)+u+(j+1) = u + p*((p-1)*k+1+j) := by
      have h : p-1+1 = p := Nat.sub_add_cancel hp.pos
      calc
        _ = u+p*((p-1)*k)+(p-1+1)*(j+1) := by ring
        _ = _ := by rw [h]; ring
    have hm := congrArg (fun x => x % p) heq
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hup] at hm
    have h0 := Nat.mod_eq_zero_of_dvd hd
    rw [Nat.add_mod, h0, zero_add, Nat.mod_mod] at hm
    by_cases h : j+1=p
    · rw [h, Nat.mod_self] at hm
      omega
    rw [Nat.mod_eq_of_lt (show j+1 < p by omega)] at hm
    exact hne hm
  split
  next h =>
    rw [sum_eq_single_of_mem (u-1) (mem_range.mpr (by omega))]
    · have heq : (p-1)*(p*k+1+(u-1))+u = p*((p-1)*k+u) := by
        rw [show p*k+1+(u-1)=p*k+u by omega]
        have h : p-1+1 = p := Nat.sub_add_cancel hp.pos
        calc
          _ = p*((p-1)*k)+(p-1+1)*u := by ring
          _ = _ := by rw [h]; ring
      unfold val
      rw [heq, padicValNat.mul hp.ne_zero (by omega), padicValNat.self hp.one_lt]
    · exact fun j hj hne => step j (mem_range.mp hj) (by omega)
  next h =>
    refine sum_eq_zero fun j hj => step j (mem_range.mp hj) ?_
    have := mem_range.mp hj
    omega

private theorem front_sum (hp : p.Prime) (hu : 0 < u) (hup : u < p) (k : ℕ) :
    ∑ j ∈ range (p*k+1), val p u j = k+∑ j ∈ range k, val p u j := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero, sum_range_zero, zero_add, sum_range_one, val]
    exact padicValNat.eq_zero_of_not_dvd fun h => hup.not_ge (Nat.le_of_dvd hu h)
  | succ k ih =>
    rw [show p*(k+1)+1 = (p*k+1)+p by ring, sum_range_add, ih,
      tail_sum hp hu hup le_rfl k, if_pos hup.le, sum_range_succ]
    omega

private theorem t_block (hp : p.Prime) {b : ℕ} (hb : b < p-1) (hr : r < p) (k : ℕ) :
    t p (p*(p-1)*k+((p-1)*r+b)) = (p-1)*k+(r-1) := by
  have hp' : 0 < p-1 := Nat.sub_pos_of_lt hp.one_lt
  have hq : (p*(p-1)*k+((p-1)*r+b))/(p-1) = p*k+r := by
    rw [show p*(p-1)*k+((p-1)*r+b) = b + (p-1)*(p*k+r) by ring,
      Nat.add_mul_div_left _ _ hp', Nat.div_eq_of_lt hb, zero_add]
  unfold t
  rw [hq, Nat.sub_mul, one_mul]
  have hkp : k ≤ p*k := Nat.le_mul_of_pos_left k hp.pos
  by_cases h : r = 0
  · subst r
    cases k with
    | zero => simp
    | succ j =>
      have he : p*(j+1)+0-1 = p-1+p*j := by rw [Nat.mul_succ]; omega
      rw [he, Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt (show p-1<p by omega)]
      rw [Nat.mul_succ] at hkp ⊢
      omega
  · rw [show p*k+r-1 = r-1+p*k by omega, Nat.add_mul_div_left _ _ hp.pos,
      Nat.div_eq_of_lt (show r-1 < p by omega)]
    omega

private theorem top (hp : p.Prime) {b : ℕ} (hb : b < p-1) (hr : r < p) (k : ℕ) :
    V p (p*(p-1)*k+((p-1)*r+b)) + (∑ j ∈ range (k+min r 1), val p (b+1) j) =
    ∑ j ∈ range (p*k+1+r), val p (b+1) j := by
  have ht := t_block hp hb hr k
  have he : p*k+1+r = k+min r 1+((p-1)*k+(r-1)+1) := by
    rw [Nat.sub_mul, one_mul]
    have hkp : k ≤ p*k := Nat.le_mul_of_pos_left k hp.pos
    omega
  have hj (j : ℕ) : R p (p*(p-1)*k+((p-1)*r+b)) j =
      (p-1)*(k+min r 1+j)+(b+1) := by
    unfold R
    rw [ht]
    have hb' : p*(p-1)*k+((p-1)*r+b)+1 =
        (p-1)*((p-1)*k+(r-1)) + ((p-1)*(k+min r 1)+(b+1)) := by
      calc
        _ = (p-1)*(p*k+r)+(b+1) := by ring
        _ = _ := by rw [show p*k+r=(p-1)*k+(r-1)+(k+min r 1) by omega]; ring
    rw [hb', Nat.add_sub_cancel_left]
    ring
  unfold V
  rw [ht, he, sum_range_add (val p (b+1)) (k+min r 1), add_comm]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  exact congrArg (padicValNat p) (hj j)

/-- The block prefix of length p-1 has constant numerator valuation k. -/
theorem value_zero (hp : p.Prime) (k b : ℕ) (hb : b < p-1) :
    V p (p*(p-1)*k+b) = k := by
  have h := top hp hb hp.pos k
  rw [front_sum hp (show 0 < b+1 by omega) (show b+1 < p by omega)] at h
  simp only [Nat.mul_zero, zero_add, min_eq_left (Nat.zero_le 1), Nat.add_zero] at h
  exact Nat.add_right_cancel h

/-- Beyond the constant prefix there is exactly one candidate multiple
of p among the new terms. The index of that multiple decides the formula. -/
theorem value_pos (hp : p.Prime) (k r b : ℕ) (hr : 0 < r) (hrp : r < p) (hb : b < p-1) :
    V p (p*(p-1)*k+((p-1)*r+b)) =
      if b+1 ≤ r then k+1 else k-padicValNat p ((p-1)*k+(b+1)) := by
  have h := top hp hb hrp k
  rw [min_eq_right hr, sum_range_succ, sum_range_add (val p (b+1)) (p*k+1) r,
    front_sum hp (show 0 < b+1 by omega) (show b+1 < p by omega),
    tail_sum hp (show 0 < b+1 by omega) (show b+1 < p by omega) hrp.le] at h
  change V p (p*(p-1)*k+((p-1)*r+b)) =
      if b+1 ≤ r then k+1 else k-val p (b+1) k
  split <;> rename_i h'
  · rw [if_pos h'] at h
    omega
  · rw [if_neg h'] at h
    omega

/-- Exact valuation excess at offsets with positive quotient by p-1. -/
theorem excess_pos (hp : p.Prime) (k r b : ℕ) (hr : 0 < r) (hrp : r < p) (hb : b < p-1) :
    E p (p*(p-1)*k+((p-1)*r+b)) =
      (if b+1 ≤ r then k+1 else k-padicValNat p ((p-1)*k+(b+1))) -
      padicValNat p ((p-1)*k+(r-1)).factorial := by
  rw [E, value_pos hp k r b hr hrp hb, t_block hp hb hrp k]

theorem first (hp : p.Prime) (_hp3 : 3 ≤ p) (k b : ℕ) (hb : b < p-1) :
    E p (p*(p-1)*k+b) = e p k := by
  have ht := t_block hp hb hp.pos k
  simp only [Nat.mul_zero, zero_add, Nat.zero_sub, Nat.add_zero] at ht
  rw [E, value_zero hp k b hb, ht, e]

theorem peak (hp : p.Prime) (hp3 : 3 ≤ p) (k : ℕ) :
    E p (p*(p-1)*k+(p-1)) = e p k + 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have h := excess_pos hp k 1 0 (by decide) hp.one_lt (by omega)
  simp only [mul_one, Nat.add_zero, zero_add, le_refl, if_true, Nat.sub_self] at h
  have hv : padicValNat p ((p-1)*k).factorial ≤ k := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < p-1 by omega)
    rw [sub_one_mul_padicValNat_factorial (p := p)]
    exact Nat.sub_le _ _
  rw [h, e]
  omega

theorem upper (hp : p.Prime) (hp3 : 3 ≤ p) (k b : ℕ) (hb : b < p*(p-1)) :
    E p (p*(p-1)*k+b) ≤ e p k + 1 := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases h : b < p-1
  · rw [first hp hp3 k b h]
    omega
  have hw : 0 < p-1 := by omega
  let r := b/(p-1)
  let a := b%(p-1)
  have ha : a < p-1 := Nat.mod_lt _ hw
  have hrp : r < p := (Nat.div_lt_iff_lt_mul hw).mpr hb
  have he : (p-1)*r+a = b := Nat.div_add_mod _ _
  have hr : 0 < r := by
    by_contra! h'
    rw [le_antisymm h' (Nat.zero_le r), Nat.mul_zero] at he
    omega
  have hv : padicValNat p ((p-1)*k).factorial ≤
      padicValNat p ((p-1)*k+(r-1)).factorial := by
    apply (padicValNat_dvd_iff_le (p := p) (Nat.factorial_ne_zero _)).mp
    exact dvd_trans pow_padicValNat_dvd (Nat.factorial_dvd_factorial (Nat.le_add_right _ _))
  rw [← he, excess_pos hp k r a hr hrp ha, e]
  split <;> omega

#print axioms value_zero
#print axioms value_pos
#print axioms excess_pos
#print axioms first
#print axioms peak
#print axioms upper

end GrossCrossings.Directional.LensBlock46
