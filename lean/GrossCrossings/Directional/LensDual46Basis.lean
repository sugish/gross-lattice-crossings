import GrossCrossings.Directional.LensDual46

/-! # Duality and reconstruction in the integral relation basis

Applying one difference reduces a positive denominator exponent by one.
After all denominator factors are gone, each further difference increases
the support by at most p-1.
-/

namespace GrossCrossings.Directional.LensDual46

open LensData46 Finset

variable {p d w : ℕ}

private theorem apply_diff (w : ℕ) (f : Vec d) (i : Fin (d+1)) :
    diff w f i = f i - if w ≤ i.val then f (prev i w) else 0 := rfl

private theorem row_step {w : ℕ} (hw : 0 < w) (c : ℕ) (j : Fin (d+1)) :
    diff w (row w (c+1) j) = row w c j := by
  ext i
  rw [apply_diff]
  by_cases hs : j.val+w ≤ i.val
  · have a : w ≤ i.val := by omega
    have b : j.val ≤ i.val := by omega
    have e : j.val ≤ (prev i w).val := by simp only [prev]; omega
    have h : i.val-j.val = ((prev i w).val-j.val)+w := by simp only [prev]; omega
    simp only [row, if_pos a, b, e, true_and, h, Nat.dvd_add_self_right,
      Nat.add_div_right _ hw]
    split
    · generalize ((prev i w).val - j.val)/w = l
      have h₁ : c+1+(l+1)-1 = (c+l)+1 := by omega
      have h₂ : c+1+l-1 = c+l := by omega
      have h₃ : c+(l+1)-1 = c+l := by omega
      rw [h₁, h₂, h₃, Nat.choose_succ_succ, Nat.cast_add, Nat.succ_eq_add_one]
      omega
    · simp
  · have hs' : (if w ≤ i.val then row w (c+1) j (prev i w) else 0) = 0 := by
      split
      · exact if_neg fun h => by simp only [prev] at h; omega
      · rfl
    rw [hs', sub_zero]
    simp [row, Nat.div_eq_of_lt (show i.val-j.val < w by omega)]

private theorem row_pow {w : ℕ} (hw : 0 < w) (c : ℕ) (j : Fin (d+1)) :
    ((diff w)^c) (row w c j) = row w 0 j := by
  induction c with
  | zero => simp
  | succ c ih => rw [pow_succ, Module.End.mul_apply, row_step hw c, ih]

private theorem row_zero (hw : 0 < w) (j i : Fin (d+1)) (h : j.val < i.val) :
    row w 0 j i = 0 := by
  unfold row
  split
  next hv =>
    have hw' := Nat.le_of_dvd (Nat.sub_pos_of_lt h) hv.2
    have hpos : 1 ≤ (i.val-j.val)/w := (Nat.le_div_iff_mul_le hw).mpr (by simpa)
    rw [zero_add, Nat.choose_eq_zero_of_lt (by omega)]
    rfl
  next => rfl

private theorem far_zero (hw : 0 < w) (j : Fin (d+1)) (s : ℕ) (i : Fin (d+1))
    (h : j.val+w*s < i.val) : ((diff w)^s) (row w 0 j) i = 0 := by
  induction s generalizing i with
  | zero =>
    rw [pow_zero, Module.End.one_apply]
    exact row_zero hw j i (by simpa using h)
  | succ s ih =>
    rw [Nat.mul_succ] at h
    rw [pow_succ', Module.End.mul_apply, apply_diff, ih i (by omega), if_pos (by omega),
      ih (prev i w) (by simp only [prev]; omega), sub_zero]

private theorem phi_early (hp : 1 < p) (i : Fin (d+1)) (f : Vec d)
    (h : ∀ j : Fin (d+1), j.val+(p-1) ≤ i.val → f j = 0) :
    phi p i f = f i := by
  rw [phi_apply hp i f, sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))]
  · simp [prev]
  · intro j hj hj0
    have hu : (p-1)*j ≤ i.val :=
      le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (mem_range.mp hj))) (t_le p i.val)
    have hv : p-1 ≤ (p-1)*j := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hj0)
    rw [h (prev i ((p-1)*j)) (by simp only [prev]; omega), mul_zero]

private theorem count_far (hp : 1 < p) (i j : ℕ) (h : j+(p-1) ≤ i) :
    chi p j ≤ t p i ∧ j + (p-1)*(t p i - chi p j) < i := by
  let w := p-1
  have hw : 0 < w := by unfold w; omega
  have hq : j/w + 1 ≤ i/w := by
    rw [← Nat.add_div_right j hw]
    exact Nat.div_le_div_right h
  have hq' : j/w ≤ i/w-1 := by omega
  have hd : j/w/p ≤ (i/w-1)/p := Nat.div_le_div_right hq'
  have hs : j/w - j/w/p ≤ i/w-1 - (i/w-1)/p := by
    have mono (a b : ℕ) (hle : a ≤ b) : a-a/p ≤ b-b/p := by
      induction b, hle using Nat.le_induction with
      | base => exact le_rfl
      | succ n _ ih =>
        have hh : (n+1)/p ≤ n/p+1 := by
          rw [← Nat.add_div_right n (show 0 < p by omega)]
          exact Nat.div_le_div_right (by omega)
        have := Nat.div_le_self n p
        have := Nat.div_le_self (n+1) p
        omega
    exact mono _ _ hq'
  change chi p j ≤ t p i at hs
  refine ⟨hs, ?_⟩
  have hr : t p i - chi p j + (j/w+1) ≤ i/w := by
    change (i/w-1-(i/w-1)/p)-(j/w-j/w/p) + (j/w+1) ≤ i/w
    have hn := Nat.div_le_self (i/w-1) p
    have hm := Nat.div_le_self (j/w) p
    omega
  have hm := le_trans (Nat.mul_le_mul_left w hr) (Nat.mul_div_le i w)
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at hm
  have hn := Nat.lt_mul_div_succ j hw
  rw [Nat.mul_add, Nat.mul_one] at hn
  change j + w*(t p i - chi p j) < i
  omega

theorem dual (hp : 1 < p) (i j : Fin (d+1)) :
    phi p i (U p j) = if i = j then 1 else 0 := by
  have hw : 0 < p-1 := by omega
  by_cases h : j.val+(p-1) ≤ i.val
  · obtain ⟨h₁,h₂⟩ := count_far hp i.val j.val h
    rw [if_neg (by omega)]
    change ((diff (p-1))^t p i.val) (row (p-1) (chi p j.val) j) i = 0
    rw [← Nat.sub_add_cancel h₁, pow_add, Module.End.mul_apply, row_pow hw]
    exact far_zero hw j _ i h₂
  rw [phi_early hp i _ (fun l hl => tri p j l (by omega))]
  split
  next h' => subst i; exact diag p j
  next h' =>
    rcases lt_or_gt_of_ne h' with hl|hl
    · exact tri p j i hl
    · unfold U row
      exact if_neg fun hh => by
        have hle := Nat.le_of_dvd (show 0 < i.val-j.val by omega) hh.2
        omega

/-- Equality of the integral coefficient functionals implies equality of vectors. -/
theorem ext_phi (hp : 1 < p) {f g : Vec d}
    (h : ∀ i, phi p i f = phi p i g) : f = g := by
  ext i
  induction i using WellFounded.induction (measure (fun j : Fin (d+1) => j.val)).wf with
  | h i ih =>
    have hzero : phi p i (f-g) = 0 := by rw [map_sub, h, sub_self]
    have hbefore (j : Fin (d+1)) (hj : j.val + (p-1) ≤ i.val) : (f-g) j = 0 := by
      have he := ih j (show j.val < i.val by omega)
      exact sub_eq_zero.mpr he
    rw [phi_early hp i _ hbefore] at hzero
    exact sub_eq_zero.mp hzero

/-- Integral reconstruction, with no extension of scalars. -/
theorem reconstruct (hp : 1 < p) (f : Vec d) :
    ∑ j : Fin (d+1), phi p j f • U p j = f := by
  apply ext_phi hp
  intro i
  rw [map_sum, sum_eq_single_of_mem i (mem_univ i)]
  · rw [map_smul, dual hp, if_pos rfl, smul_eq_mul, mul_one]
  · intro j _ hji
    rw [map_smul, dual hp, if_neg (Ne.symm hji), smul_zero]

#print axioms dual
#print axioms ext_phi
#print axioms reconstruct

end GrossCrossings.Directional.LensDual46
