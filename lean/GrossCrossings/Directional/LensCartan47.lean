import GrossCrossings.Directional.LensLucas47

/-! # The two coefficient tests for the odd-prime Cartan equations

The coefficients are signed: the term with index i has coefficient (-1)^i a i.
The inputs are explicit coefficient equations. No topological action is postulated.
-/

namespace GrossCrossings.Directional.LensCartan47

open Finset LensLucas47

/-- The coefficient at index zero for the p-th power, with arbitrary initial exponents. -/
def PpRaw (p n b k : ℕ) (a : ℕ → ZMod p) : Prop :=
  ∑ j ∈ range (p+1), a (w p*j) * ((n-w p*j).choose j : ZMod p) *
    ((b+w p*j).choose (p-j) : ZMod p) =
  (k.choose p : ZMod p) * ∑ j ∈ range (p*w p+1),
    (-1 : ZMod p)^j * a j * ((p*w p).choose j : ZMod p)

/-- The coefficient at index i for the first power. -/
def P1Raw (p n b k : ℕ) (a : ℕ → ZMod p) (i : ℕ) : Prop :=
  a i * ((b+i : ℕ) : ZMod p) + a (i+w p) * ((n-w p-i : ℕ) : ZMod p) =
    (k : ZMod p) * ∑ j ∈ range (w p+1), (-1 : ZMod p)^j * a (i+j) *
      ((w p).choose j : ZMod p)

def Pp (p : ℕ) (a : ℕ → ZMod p) : Prop := PpRaw p (m p) (m p-L p) (K p) a

def P1 (p : ℕ) (a : ℕ → ZMod p) (i : ℕ) : Prop := P1Raw p (m p) (m p-L p) (K p) a i

variable {p i : ℕ}

theorem signed_sum (hp : p.Prime) (a : ℕ → ZMod p) (i : ℕ) :
    ∑ j ∈ range (w p+1), (-1 : ZMod p)^j * a (i+j) * ((w p).choose j : ZMod p) =
    (∑ j ∈ range (p-1), a (i+j+1)) + a i := by
  trans ∑ j ∈ range (w p+1), a (i+j)
  · refine sum_congr rfl fun j hj => ?_
    rw [w_sign hp (Nat.le_of_lt_succ (mem_range.mp hj)), mul_right_comm, ← mul_pow,
      neg_one_mul, neg_neg, one_pow, one_mul]
  · rw [sum_range_succ']
    simp only [w, ← Nat.add_assoc, Nat.add_zero]

theorem signed_sum_p (hp : p.Prime) (h3 : 3 ≤ p) (a : ℕ → ZMod p) :
    ∑ j ∈ range (p*w p+1), (-1 : ZMod p)^j * a j * ((p*w p).choose j : ZMod p) =
    (∑ j ∈ range (p-1), a (p*(j+1))) + a 0 := by
  let S := (range (w p+1)).image (fun t => p*t)
  have hs : S ⊆ range (p*w p+1) := by
    intro j hj
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (Nat.lt_succ_of_le <| Nat.mul_le_mul_left _
      (Nat.le_of_lt_succ (mem_range.mp ht)))
  rw [← sum_subset hs (fun j hj hnj => by
    have hle : j ≤ p*w p := Nat.le_of_lt_succ (mem_range.mp hj)
    have hnd : ¬p ∣ j := by
      rintro ⟨t, rfl⟩
      exact hnj (mem_image.mpr ⟨t, mem_range.mpr (Nat.lt_succ_of_le
        (Nat.le_of_mul_le_mul_left hle hp.pos)), rfl⟩)
    rw [pw_zero hp hle hnd, mul_zero])]
  unfold S
  rw [sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]
  trans ∑ j ∈ range (w p+1), a (p*j)
  · refine sum_congr rfl fun j hj => ?_
    rw [pw_sign hp (Nat.le_of_lt_succ (mem_range.mp hj)), pow_mul,
      (hp.odd_of_ne_two (by omega)).neg_one_pow, mul_right_comm, ← mul_pow,
      neg_one_mul, neg_neg, one_pow, one_mul]
  · rw [sum_range_succ', Nat.mul_zero]
    rfl

theorem sum_zero_of_digits {n b k : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (a : ℕ → ZMod p)
    (hn : ∀ j, 0 < j → j ≤ p → ((n-w p*j).choose j : ZMod p) = 0)
    (hb : (b.choose p : ZMod p) = -1) (hk : (k.choose p : ZMod p) = -1)
    (h : PpRaw p n b k a) : ∑ j ∈ range (p-1), a (p*(j+1)) = 0 := by
  unfold PpRaw at h
  rw [sum_eq_single 0, hk, signed_sum_p hp h3, neg_one_mul] at h
  · simp only [Nat.mul_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      Nat.add_zero, hb, mul_neg_one] at h
    exact add_right_cancel (b := a 0) ((neg_inj.mp h).symm.trans (zero_add _).symm)
  · intro j hj hj0
    rw [hn j (Nat.pos_of_ne_zero hj0) (Nat.le_of_lt_succ (mem_range.mp hj)),
      mul_zero, zero_mul]
  · simp

theorem sum_zero (hp : p.Prime) (h3 : 3 ≤ p) (a : ℕ → ZMod p)
    (h : Pp p a) : ∑ j ∈ range (p-1), a (p*(j+1)) = 0 :=
  sum_zero_of_digits hp h3 a (fun _ => shift_zero hp) (mL_neg hp h3) (K_neg hp h3) h

theorem relation_of_casts {n b k : ℕ} (hp : p.Prime) (a : ℕ → ZMod p)
    (hn : (n : ZMod p) = -1) (hb : (b : ZMod p) = 1) (hk : (k : ZMod p) = 1)
    (hi : i+w p ≤ n) (h : P1Raw p n b k a i) :
    (i : ZMod p) * (a i - a (i+(p-1))) = ∑ j ∈ range (p-1), a (i+j+1) := by
  have hw : (w p : ZMod p) = -1 := by
    unfold w
    rw [Nat.cast_sub hp.pos, ZMod.natCast_self, Nat.cast_one, zero_sub]
  unfold P1Raw at h
  rw [signed_sum hp, Nat.cast_add, hb, Nat.cast_sub (by omega : i ≤ n-w p),
    Nat.cast_sub (by omega : w p ≤ n), hn, hw, hk, one_mul] at h
  change (i : ZMod p) * (a i - a (i+w p)) = _
  apply add_right_cancel (b := a i)
  rw [← h]
  ring

theorem relation (hp : p.Prime) (h3 : 3 ≤ p) (a : ℕ → ZMod p)
    (hi : i ≤ p^2-1) (h : P1 p a i) :
    (i : ZMod p) * (a i - a (i+(p-1))) = ∑ j ∈ range (p-1), a (i+j+1) := by
  have hs : p ≤ p^2 := Nat.le_self_pow (by decide) _
  have ht : 2*p^2 ≤ p^3 := by
    calc
      _ ≤ p*p^2 := Nat.mul_le_mul_right _ (by omega)
      _ = p^3 := by ring
  have hn : (m p : ZMod p) = -1 := by
    unfold m
    rw [Nat.cast_sub (by omega : 1 ≤ p^3), Nat.cast_pow, ZMod.natCast_self,
      zero_pow (by decide : 3 ≠ 0), Nat.cast_one, zero_sub]
  have hb : ((m p-L p : ℕ) : ZMod p) = 1 := by
    have hle : L p ≤ m p := by
      unfold L m w
      rw [Nat.sub_mul, one_mul, mul_add, ← pow_two, mul_comm p 2]
      omega
    rw [Nat.cast_sub hle, hn]
    unfold L w
    rw [Nat.cast_mul, Nat.cast_sub hp.pos, Nat.cast_add, ZMod.natCast_self,
      Nat.cast_one, Nat.cast_ofNat]
    ring
  have hk : (K p : ZMod p) = 1 := by
    unfold K
    rw [Nat.cast_add, Nat.cast_sub (by omega : p ≤ 2*p^3-p^2),
      Nat.cast_sub (by omega : p^2 ≤ 2*p^3), Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      ZMod.natCast_self, Nat.cast_one]
    ring
  exact relation_of_casts hp a hn hb hk (by unfold w m; omega) h

#print axioms sum_zero
#print axioms relation

end GrossCrossings.Directional.LensCartan47
