import GrossCrossings.Directional.LensDirect46Level

/-! # The fixed-order tests describe the mixed relation lattice

Raising the order from (p-1)k to t(i) adds a combination of fixed-order
tests at strictly smaller eligible indices. This is unitriangular in i.
-/

namespace GrossCrossings.Directional.LensDirect46

open LensDual46 LensData46 LensTail46 Submodule

variable {d p i k n : ℕ}

theorem order_bounds (hp : 1 < p) (hi : p*(p-1)*k ≤ i) :
    (p-1)*k ≤ t p i ∧ (p-1)*t p i+(p-1)*k ≤ i := by
  let q := i/(p-1)
  have hq : p*k ≤ q := by
    apply (Nat.le_div_iff_mul_le (show 0 < p-1 by omega)).mpr
    rw [Nat.mul_right_comm p k]
    exact hi
  have ht : t p i = q-1-(q-1)/p := rfl
  constructor
  · rw [ht]
    by_cases hb : (q-1)/p < k
    · rw [Nat.sub_mul, one_mul]
      omega
    · have h₁ := Nat.mul_le_mul_left (p-1) (show k ≤ (q-1)/p by omega)
      have h₂ := Nat.mul_div_le (q-1) p
      rw [Nat.sub_mul p 1 ((q-1)/p),one_mul] at h₁
      have := Nat.le_mul_of_pos_left ((q-1)/p) (show 0 < p by omega)
      omega
  · have hk : k-1 ≤ (q-1)/p := by
      apply (Nat.le_div_iff_mul_le (show 0 < p by omega)).mpr
      rw [Nat.sub_mul, one_mul, Nat.mul_comm k]
      omega
    have h₁ := Nat.le_mul_of_pos_left k (show 0 < p by omega)
    rw [← Nat.mul_add]
    exact (Nat.mul_le_mul_left _ (show t p i+k ≤ q by omega)).trans (Nat.mul_div_le _ _)

private theorem raised (hp : 1 < p) (f : Vec d) (a : ℤ)
    (l : Fin (d+1)) (hn : (p-1)*k ≤ n) (hl : (p-1)*n+(p-1)*k ≤ l.val)
    (hlo : ∀ b : Fin (d+1), b.val < l.val → p*(p-1)*k ≤ b.val →
      a ∣ ((diff (p-1))^((p-1)*k)) f b) :
    a ∣ ((diff (p-1))^n) f l - ((diff (p-1))^((p-1)*k)) f l := by
  induction n generalizing l with
  | zero =>
    rw [show (p-1)*k = 0 by omega, sub_self]
    exact dvd_zero a
  | succ n ih =>
    by_cases he : (p-1)*k = n+1
    · rw [he, sub_self]
      exact dvd_zero a
    rw [Nat.mul_succ] at hl
    let b := prev l (p-1)
    have hb : b.val = l.val-(p-1) := rfl
    have hlt : b.val < l.val := by omega
    have hn' : (p-1)*k ≤ n := by omega
    have hb' : p*(p-1)*k ≤ b.val := by
      have hm := Nat.mul_le_mul_left (p-1) hn'
      rw [Nat.sub_mul p 1 ((p-1)*k), one_mul, ← Nat.mul_assoc] at hm
      have := Nat.le_mul_of_pos_left ((p-1)*k) (show 0 < p by omega)
      rw [← Nat.mul_assoc] at this
      omega
    have h₁ := ih l hn' (by omega) hlo
    have h₂ := ih b hn' (by omega) (fun c hc => hlo c (hc.trans hlt))
    have h₃ := dvd_add h₂ (hlo b hlt hb')
    rw [sub_add_cancel] at h₃
    rw [diff_step f l (by omega), sub_right_comm]
    exact dvd_sub h₁ h₃

theorem span_iff_fixed (hp : 1 < p) (f : Vec d) :
    f ∈ span ℤ (Set.range (rel p d (U p))) ↔ fixed p f := by
  rw [mem_span_iff hp f]
  constructor
  · intro h k l
    have aux (i : ℕ) : ∀ b : Fin (d+1), b.val=i →
        p*(p-1)*k ≤ b.val → b.val+(p-1)*k ≤ d →
          (p:ℤ)^(k+1) ∣ ((diff (p-1))^((p-1)*k)) f b := by
      induction i using Nat.strong_induction_on with
      | h i ih =>
        intro b he hb hu
        obtain ⟨hn,hl⟩ := order_bounds hp hb
        have hc := raised hp f ((p:ℤ)^(k+1)) b hn hl
          (fun c hc hc' => ih c.val (by omega) c rfl hc' (by omega))
        have ht : k ≤ min (b.val/(p*(p-1))) ((d-b.val)/(p-1)) := by
          refine le_min ?_ ?_
          · apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) (by omega))).mpr
            rw [Nat.mul_comm]
            exact hb
          · apply (Nat.le_div_iff_mul_le (by omega : 0 < p-1)).mpr
            rw [Nat.mul_comm]
            omega
        have hd := (pow_dvd_pow (p:ℤ) (Nat.add_le_add_right ht 1)).trans (h b)
        have hf := dvd_sub hd hc
        change _ ∣ ((diff (p-1))^(t p b.val)) f b - _ at hf
        rw [sub_sub_cancel] at hf
        exact hf
    exact aux l.val l rfl
  · intro h l
    let k := min (l.val/(p*(p-1))) ((d-l.val)/(p-1))
    have h₁ : p*(p-1)*k ≤ l.val := (Nat.mul_le_mul_left _ (min_le_left _ _)).trans
      (Nat.mul_div_le _ _)
    have h₂ : (p-1)*k ≤ d-l.val := (Nat.mul_le_mul_left _ (min_le_right _ _)).trans
      (Nat.mul_div_le _ _)
    obtain ⟨hn,hl⟩ := order_bounds hp h₁
    have hc := raised hp f ((p:ℤ)^(k+1)) l hn hl (fun c hc h₃ => h k c h₃ (by omega))
    have hd := dvd_add hc (h k l h₁ (by omega))
    rw [sub_add_cancel] at hd
    exact hd

theorem span_iff_levels (hp : 1 < p) (f : Vec d) :
    f ∈ span ℤ (Set.range (rel p d (U p))) ↔ levels p f :=
  (span_iff_fixed hp f).trans (fixed_iff_levels hp f)

#print axioms span_iff_levels

end GrossCrossings.Directional.LensDirect46
